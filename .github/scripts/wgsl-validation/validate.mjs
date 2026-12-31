import { readdirSync, readFileSync } from 'node:fs';
import { create } from 'webgpu';

// Dawn's null backend runs Tint without a physical GPU.
const gpu = create(['backend=null']);
const adapter = await gpu.requestAdapter();
const device = await adapter.requestDevice();

// Follow the *_WGSL constants so shared fragments stay in Rust's include order.
const rust = readFileSync('src/gpu/mod.rs', 'utf8');
const modules = [...rust.matchAll(/\bconst\s+(\w+_WGSL)\s*:\s*&str\s*=\s*([^;]+);/g)];
const unused = new Set(readdirSync('src/gpu').filter(file => file.endsWith('.wgsl')));
if (!modules.length) throw new Error('No WGSL modules found in src/gpu/mod.rs');

for (const [, name, expression] of modules) {
  const parts = expression.trim().match(/^concat!\(([\s\S]*)\)$/)?.[1] ?? expression;
  const code = parts.trim().replace(/,$/, '').split(',').map(part => {
    if (part.trim() === '"\\n"') return '\n';
    const file = part.trim().match(/^include_str!\("([\w.-]+\.wgsl)"\)$/)?.[1];
    if (!file) throw new Error(`Unsupported WGSL expression in ${name}: ${part}`);
    unused.delete(file);
    return readFileSync(`src/gpu/${file}`, 'utf8');
  }).join('');

  device.pushErrorScope('validation');
  device.createShaderModule({ label: name, code });
  const error = await device.popErrorScope();
  if (error) {
    console.error(name, error.message);
    process.exitCode = 1;
  }
}
device.destroy();
if (unused.size) throw new Error(`WGSL files missing from modules: ${[...unused].join(', ')}`);
