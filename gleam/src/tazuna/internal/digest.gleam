pub fn sha256(bits: BitArray) -> String {
  sha256_hex(bits)
}

@external(erlang, "tazuna_launch_ffi", "sha256_hex")
fn sha256_hex(bits: BitArray) -> String
