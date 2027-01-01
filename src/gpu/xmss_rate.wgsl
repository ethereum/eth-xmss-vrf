// Consume one of the 17 lanes of a Keccak rate block. A zero input squeezes
// the old lane. Constant indices avoid spilling the two states to local memory.
fn rate_lane(s: ptr<function, array<vec2<u32>, 25>>, pos: ptr<function, u32>, v: vec2<u32>) -> vec2<u32> {
    var out: vec2<u32>;
    switch *pos {
        case 0u: { out = (*s)[0]; (*s)[0] ^= v; }
        case 1u: { out = (*s)[1]; (*s)[1] ^= v; }
        case 2u: { out = (*s)[2]; (*s)[2] ^= v; }
        case 3u: { out = (*s)[3]; (*s)[3] ^= v; }
        case 4u: { out = (*s)[4]; (*s)[4] ^= v; }
        case 5u: { out = (*s)[5]; (*s)[5] ^= v; }
        case 6u: { out = (*s)[6]; (*s)[6] ^= v; }
        case 7u: { out = (*s)[7]; (*s)[7] ^= v; }
        case 8u: { out = (*s)[8]; (*s)[8] ^= v; }
        case 9u: { out = (*s)[9]; (*s)[9] ^= v; }
        case 10u: { out = (*s)[10]; (*s)[10] ^= v; }
        case 11u: { out = (*s)[11]; (*s)[11] ^= v; }
        case 12u: { out = (*s)[12]; (*s)[12] ^= v; }
        case 13u: { out = (*s)[13]; (*s)[13] ^= v; }
        case 14u: { out = (*s)[14]; (*s)[14] ^= v; }
        case 15u: { out = (*s)[15]; (*s)[15] ^= v; }
        default: { out = (*s)[16]; (*s)[16] ^= v; }
    }
    *pos += 1u;
    if (*pos == 17u) {
        keccak_f1600(s);
        *pos = 0u;
    }
    return out;
}
