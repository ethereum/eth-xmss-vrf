using System.Buffers.Binary;
using Ethereum.PostQuantum.Xmss;
using NUnit.Framework;

namespace Ethereum.PostQuantum.Xmss.Tests;

public sealed class LeanXmssTests
{
    private static byte[] Filled(int len, byte value)
    {
        byte[] result = new byte[len];
        Array.Fill(result, value);
        return result;
    }

    private static string FixturePath(string name)
    {
        DirectoryInfo? dir = new(TestContext.CurrentContext.TestDirectory);
        while (dir != null)
        {
            string candidate = Path.Combine(dir.FullName, "tests", "lean_xmss", name);
            if (File.Exists(candidate))
            {
                return candidate;
            }
            dir = dir.Parent;
        }
        throw new FileNotFoundException($"Could not locate tests/lean_xmss/{name}");
    }

    [Test]
    public void SignsAndVerifiesAcrossRange()
    {
        byte[] seed = Filled(32, 7);
        byte[] message = Filled(40, 0x42);
        byte[] other = Filled(40, 0x43);

        Assert.Throws<LeanXmssException>(() => XmssSecretKey.FromSeedPruned(seed, 33));

        using XmssSecretKey key = XmssSecretKey.FromSeedPruned(seed, 3);
        Assert.That(key.GetLeafIndices(), Is.EqualTo((0u, 7u)));
        Assert.That(key.ToBytes(), Is.EqualTo(seed));

        byte[] pk = key.GetPublicKey();
        Assert.That(pk, Has.Length.EqualTo(40));

        Assert.Throws<LeanXmssException>(() => key.Sign(message, 8));

        byte[] sig = key.Sign(message, 5);
        Assert.That(sig, Has.Length.EqualTo(2264));
        Assert.That(BinaryPrimitives.ReadUInt32BigEndian(sig.AsSpan(0, 4)), Is.EqualTo(5u));

        Assert.That(LeanXmss.Verify(pk, message, sig), Is.True);
        Assert.That(LeanXmss.Verify(pk, other, sig), Is.False);

        byte[] moved = (byte[])sig.Clone();
        BinaryPrimitives.WriteUInt32BigEndian(moved.AsSpan(0, 4), 6u);
        Assert.That(LeanXmss.Verify(pk, message, moved), Is.False);

        byte[] cache = key.CacheToBytes();
        using XmssSecretKey loaded = XmssSecretKey.FromCacheBytes(seed, pk, cache);
        Assert.That(loaded.GetPublicKey(), Is.EqualTo(pk));
        Assert.That(loaded.Sign(message, 5), Is.EqualTo(sig));
        Assert.Throws<LeanXmssException>(() => XmssSecretKey.FromCacheBytes(seed, pk, cache.AsSpan(1)));

        Assert.That(LeanXmss.ProtocolVersion, Is.GreaterThanOrEqualTo(1u));
    }

    [Test]
    public void KnownAnswerAndRejectVectors()
    {
        string[] parts = File.ReadAllText(FixturePath("known_answer.hex"))
            .Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries);
        byte[] pk = Convert.FromHexString(parts[0]);
        byte[] sig = Convert.FromHexString(parts[1]);
        byte[] msg = new byte[40];
        for (int i = 0; i < 40; i++)
        {
            msg[i] = (byte)((7 * i + 3) % 256);
        }
        Assert.That(LeanXmss.Verify(pk, msg, sig), Is.True);

        string[] lines = File.ReadAllLines(FixturePath("known_answer_rejects.hex"));
        Assert.That(lines, Has.Length.EqualTo(11));
        foreach (string line in lines)
        {
            int sp = line.IndexOf(' ');
            string name = line[..sp];
            string hex = string.Concat(line[(sp + 1)..].Where(c => !char.IsWhiteSpace(c)));
            byte[] raw = Convert.FromHexString(hex);
            Assert.That(
                LeanXmss.Verify(raw.AsSpan(0, 40), raw.AsSpan(40, 40), raw.AsSpan(80)),
                Is.False,
                $"reject vector unexpectedly verified: {name}");
        }
    }
}
