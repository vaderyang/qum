import QumProofs.AuthenticatedRecords
import QumProofs.FragmentedInput
import QumProofs.KeyBounds
import QumProofs.RecordInputs
import QumProofs.PolicySpec
import QumProofs.HeaderBounds
import QumProofs.ProtectedKeys
import QumProofs.EnvelopeLaws
import QumProofs.Lookup
import QumProofs.RecordRoundTrip
import QumProofs.Records
import QumProofs.Envelope
import QumProofs.KeyFiles
import QumProofs.Hmac
import QumProofs.ChaChaAead
import QumProofs.Wide
import QumProofs.Fips202Tables
import QumProofs.KeccakPrims
import QumProofs.NttInv
import QumProofs.MultiplyNtts
import QumProofs.Inverse
import QumProofs.RoundTrip
import QumProofs.PolyMul
import QumProofs.RustPolyMul
import QumProofs.PolyAddSub
import QumProofs.Codec
import QumProofs.Sampling
import QumProofs.ExecPrims
import QumProofs.Kpke
import QumProofs.XWing
import QumProofs.Mlkem1024
import QumProofs.Stream
import QumProofs.FiniteStream
import QumProofs.Argon2Derive
import QumProofs.MldsaParameters
import QumProofs.MldsaNtt
import QumProofs.MldsaBall
import QumProofs.MldsaSample
import QumProofs.MldsaExpand
import QumProofs.MldsaPacking
import QumProofs.MldsaShakeParts
import QumProofs.MldsaExpandMask
import QumProofs.MldsaKeyGen
import QumProofs.MldsaPrehash
import QumProofs.MldsaCommitment
import QumProofs.MldsaProduct
import QumProofs.MldsaHash
import QumProofs.MldsaSignLoop
import QumProofs.MldsaVerify
import QumProofs.MldsaSignMath
import QumProofs.MldsaSigCodec
import QumProofs.MldsaSign
import QumProofs.SlhdsaInternal
import QumProofs.FrodoApi
import QumProofs.FrodoCompare
import QumProofs.FrodoMessage
import QumProofs.FrodoNoise
import QumProofs.FrodoProducts
/-! Prints the axioms the main theorem depends on. Expected:
    `[propext, Classical.choice, Quot.sound]` — in particular no `sorryAx`
    and no `Lean.ofReduceBool` (no `native_decide`). -/
#print axioms qum.ntt.ntt_spec
#print axioms qum.ntt.ntt_inv_spec
#print axioms qum.ntt.multiply_ntts_spec
#print axioms Spec.nttInv_ntt
#print axioms qum.ntt.ntt_inv_ntt_spec
#print axioms Spec.ntt_polyMul
#print axioms qum.ntt.rust_poly_mul_spec
#print axioms qum.ntt.poly_add_spec
#print axioms qum.ntt.poly_sub_spec
#print axioms qum.compress_spec
#print axioms qum.decompress_spec
#print axioms qum.byte_encode_spec
#print axioms qum.byte_decode_spec
#print axioms qum.cbd_spec
#print axioms qum.rej_sample_spec
#print axioms qum.sampleNTT_blocks
#print axioms qum.kpke_keygen_spec
#print axioms qum.kpke_encrypt_spec
#print axioms qum.kpke_decrypt_spec
#print axioms qum.keygen_internal_spec
#print axioms qum.check_ek_spec
#print axioms qum.encaps_internal_spec
#print axioms qum.ciphertext_diff_spec
#print axioms qum.ct_select_spec
#print axioms qum.decaps_internal_spec
#print axioms qum.mlkem_keygen_internal_spec
#print axioms qum.mlkem_keygen_spec
#print axioms qum.mlkem_encaps_internal_spec
#print axioms qum.mlkem_encaps_spec
#print axioms qum.mlkem_decaps_spec
#print axioms qum.kpke_keygen_spec_for
#print axioms qum.kpke_encrypt_spec_for
#print axioms qum.kpke_decrypt_spec_for
#print axioms qum.keygen_internal_spec_for
#print axioms qum.check_ek_spec_for
#print axioms qum.encaps_internal_spec_for
#print axioms qum.decaps_internal_spec_for
#print axioms qum.ciphertext_diff_spec_for
#print axioms qum.ct_select_spec_for
#print axioms qum.mlkem1024_keygen_internal_spec
#print axioms qum.mlkem1024_keygen_spec
#print axioms qum.mlkem1024_encaps_internal_spec
#print axioms qum.mlkem1024_encaps_spec
#print axioms qum.mlkem1024_decaps_spec
#print axioms qum.from_seed_spec
#print axioms qum.generate_spec
#print axioms qum.sk_from_bytes_spec
#print axioms qum.sk_to_bytes_spec
#print axioms qum.sk_drop_spec
#print axioms qum.encode_spec
#print axioms qum.public_key_spec
#print axioms qum.pk_to_bytes_spec
#print axioms qum.pk_from_bytes_spec
#print axioms qum.combiner_spec
#print axioms qum.encapsulate_derand_spec
#print axioms qum.encapsulate_spec
#print axioms qum.decapsulate_spec
#print axioms Spec.nonce_inj
#print axioms Spec.decryptFile_encryptFile
#print axioms qum.payload_key_spec
#print axioms qum.nonce_spec
#print axioms qum.make_header_spec
#print axioms qum.seal_chunk_spec
#print axioms qum.open_chunk_spec
#print axioms qum.encrypt_bytes_derand_spec
#print axioms qum.encrypt_bytes_spec
#print axioms qum.decrypt_bytes_spec
#print axioms qum.decrypt_encrypt_bytes
#print axioms Spec.Exec.decideEkValid_eq_classical
#print axioms Spec.Exec.decideEkValidFor_eq_classical
#print axioms Spec.Exec.sampleBlocks.eq_1
#print axioms qum.stream_core.read_full_spec
#print axioms qum.stream_core.chunks_spec
#print axioms qum.stream_core.encrypt_derand_spec
#print axioms qum.stream_core.encrypt_spec
#print axioms qum.stream_core.decryptionTranscript_result
#print axioms qum.stream_core.decrypt_spec
#print axioms qum.stream_core.FiniteStream.encrypt_finite
#print axioms qum.stream_core.FiniteStream.decrypt_finite
#print axioms Fips202.offsets_algorithm2
#print axioms Fips202.pi_algorithm3
#print axioms Fips202.rc_algorithms5_6
#print axioms qum.keccak.rc_spec
#print axioms qum.keccak.round_spec
#print axioms qum.keccak.keccak_f1600_spec
#print axioms qum.keccak.absorb_bytes_spec
#print axioms qum.keccak.squeeze_block_spec
#print axioms qum.keccak.absorb_spec
#print axioms qum.keccak.sponge_spec
#print axioms qum.keccak.shake128Blocks_spec
#print axioms qum.keccak.h_spec
#print axioms qum.keccak.sha3_512_spec
#print axioms qum.keccak.g_spec
#print axioms qum.keccak.j_spec
#print axioms qum.keccak.prf_spec
#print axioms qum.keccak.shake128_init_spec
#print axioms qum.keccak.shake256_spec
#print axioms qum.keccak.shake256_96_spec
#print axioms qum.keccak.sample_loop_spec
#print axioms qum.keccak.sample_ntt_spec
#print axioms qum.exec_primsOK
#print axioms qum.exec_xPrimsOK
#print axioms Fips202.rot_lane
#print axioms qum.keccak.padding_bits_spec

#print axioms qum.chacha.quarter_spec
#print axioms qum.chacha.double_round_spec
#print axioms qum.chacha.block_spec
#print axioms qum.chacha.xor_prefix_spec
#print axioms qum.chacha.crypt_spec
#print axioms qum.poly1305.product_mod
#print axioms qum.poly1305.update_spec
#print axioms qum.poly1305.finish_spec
#print axioms RFC8439.absorb_padded
#print axioms qum.poly1305.authenticate_spec
#print axioms qum.chacha.valid_tag_spec
#print axioms qum.chacha.seal_spec
#print axioms qum.chacha.open_spec
#print axioms RFC8439.aeadCorrect
#print axioms qum.exec_aeadOK

#print axioms qum.x25519.carry_spec
#print axioms qum.x25519.product_spec
#print axioms qum.x25519.mul_spec
#print axioms qum.x25519.square_spec
#print axioms qum.x25519.add_spec
#print axioms qum.x25519.sub_spec
#print axioms qum.x25519.canonical_spec
#print axioms qum.x25519.decode_spec
#print axioms qum.x25519.encode_spec
#print axioms qum.x25519.clamp_spec
#print axioms qum.x25519.cswap_spec
#print axioms qum.x25519.invert_spec
#print axioms qum.x25519.ladder_step_spec
#print axioms qum.x25519.rfc_ladder
#print axioms qum.x25519.ladder_loop_spec
#print axioms qum.x25519.x25519_spec
#print axioms qum.x25519.x25519_base_spec

#print axioms qum.blake2b.mix_spec
#print axioms qum.blake2b.round_spec
#print axioms qum.blake2b.compress_spec
#print axioms qum.blake2b.load_word_spec
#print axioms qum.blake2b.read_words_spec
#print axioms qum.blake2b.write_words_spec
#print axioms qum.blake2b.Hasher.update_spec
#print axioms qum.blake2b.hash_spec
#print axioms qum.kdf.algorithm.blamka_spec
#print axioms qum.kdf.algorithm.permute_spec
#print axioms qum.kdf.algorithm.compress_spec
#print axioms qum.kdf.algorithm.segment_length_spec
#print axioms qum.kdf.algorithm.reference_lane_spec
#print axioms qum.kdf.algorithm.reference_column_spec
#print axioms qum.kdf.algorithm.initial_hash_spec
#print axioms qum.kdf.algorithm.hash_long_spec
#print axioms qum.kdf.algorithm.initial_block_spec
#print axioms qum.kdf.algorithm.initialize_memory_spec
#print axioms qum.kdf.algorithm.address_block_spec
#print axioms qum.kdf.algorithm.independent_word_spec
#print axioms qum.kdf.algorithm.fill_segment_spec
#print axioms qum.kdf.algorithm.fill_spec
#print axioms qum.kdf.algorithm.finalize_spec
#print axioms qum.kdf.algorithm.derive_spec

#print axioms qum.mldsa.arith.reduce_once_spec
#print axioms qum.mldsa.arith.add_q_spec
#print axioms qum.mldsa.arith.sub_q_spec
#print axioms qum.mldsa.arith.reduce_product_spec
#print axioms qum.mldsa.arith.mul_q_spec
#print axioms qum.mldsa.arith.from_signed_spec
#print axioms qum.mldsa.arith.centered_spec
#print axioms qum.mldsa.arith.outside_bound_spec
#print axioms qum.mldsa.arith.power2round_spec
#print axioms qum.mldsa.arith.decompose_spec
#print axioms qum.mldsa.arith.high_bits_spec
#print axioms qum.mldsa.arith.low_bits_spec
#print axioms qum.mldsa.arith.make_hint_spec
#print axioms qum.mldsa.arith.use_hint_spec
#print axioms qum.mldsa.arith.zetas_spec
#print axioms qum.mldsa.arith.ntt_spec
#print axioms qum.mldsa.arith.ntt_inv_spec
#print axioms qum.mldsa.arith.product_spec
#print axioms qum.mldsa.arith.add_product_spec
#print axioms qum.mldsa.matrix_product_row_spec
#print axioms qum.mldsa.ntt_vector_spec
#print axioms qum.mldsa.sampling.ball_index_spec
#print axioms qum.mldsa.sampling.ball_insert_spec
#print axioms qum.mldsa.sampling.sample_in_ball_spec
#print axioms qum.mldsa.sampling.rej_ntt_poly_spec
#print axioms qum.mldsa.sampling.rej_bounded_poly_spec
#print axioms qum.mldsa.sampling.expand_a_spec
#print axioms qum.mldsa.sampling.expand_s_spec
#print axioms qum.mldsa.sampling.expand_mask_spec
#print axioms qum.mldsa.codec.simple_bit_pack_spec
#print axioms qum.mldsa.codec.bit_pack_spec
#print axioms qum.mldsa.codec.simple_bit_unpack_spec
#print axioms qum.mldsa.codec.bit_unpack_spec
#print axioms qum.mldsa.params_spec
#print axioms qum.mldsa.public_key_len_spec
#print axioms qum.mldsa.secret_key_len_spec
#print axioms qum.mldsa.signature_len_spec
#print axioms qum.mldsa.keygen_internal_invalid_length
#print axioms qum.mldsa.sign_internal_invalid_length
#print axioms qum.mldsa.verify_internal_invalid_length
#print axioms qum.mldsa.pk_encode_spec
#print axioms qum.mldsa.sk_encode_spec
#print axioms qum.mldsa.sk_decode_spec
#print axioms qum.mldsa.keygen_internal_spec
#print axioms qum.keccak.shake128_spec
#print axioms qum.keccak.shake256_parts_spec
#print axioms qum.mldsa.message_hash_spec
#print axioms qum.mldsa.private_seed_spec
#print axioms qum.mldsa.commitment_hash_spec
#print axioms qum.mldsa.sign_loop_spec
#print axioms Fips204.signLoop_of_acceptance
#print axioms qum.mldsa.sampling.sample_in_ball_canonical
#print axioms qum.mldsa.norm_bad_spec
#print axioms qum.mldsa.high_bits_poly_spec
#print axioms qum.mldsa.codec.hint_bit_unpack_spec
#print axioms qum.mldsa.verify_commitment_spec
#print axioms qum.mldsa.verify_internal_spec
#print axioms qum.mldsa.sign_matrix_rows_spec
#print axioms qum.mldsa.sign_responses_spec
#print axioms qum.mldsa.sign_hints_spec
#print axioms qum.mldsa.codec.hint_bit_pack_spec
#print axioms qum.mldsa.codec.sig_encode_spec
#print axioms Fips204.sub_eq_add_then_sub
#print axioms qum.mldsa.sign_iteration_spec
#print axioms qum.mldsa.sign_internal_spec
#print axioms qum.wide.wrapping_add128_words_spec
#print axioms qum.mldsa.sampling.at_least_eq

#print axioms qum.keccak.sha3_fragments_spec
#print axioms qum.keccak.hmac_sha3_512_spec

#print axioms QumV3.parse_publicFile
#print axioms QumV3.fingerprint_input_injective
#print axioms QumV3.parse_lockedFile
#print axioms QumV3.reject_before_derive
#print axioms qum.keys.wire.protection_spec
#print axioms qum.keys.wire.unlock_rejects_before_kdf
#print axioms qum.keys.wire.unlock_password_rejects_before_kdf
#print axioms qum.keys.wire.fingerprint_spec
#print axioms QumV3.parse_canonical
#print axioms QumV3.unique_selection
#print axioms QumV3.honest_recipient
#print axioms QumV3.header_coverage
#print axioms qum.envelope.digest_spec
#print axioms qum.envelope.zero_mask_spec
#print axioms qum.envelope.eq_mask_spec
#print axioms qum.chacha.open_masked_spec

#print axioms QumV3.release_iff
#print axioms QumV3.signed_release_requires
#print axioms QumV3.pinned_release_requires
#print axioms QumV3.slhdsa_release_requires
#print axioms QumV3.composite_release_requires
#print axioms QumV3.pinned_slhdsa_release_requires
#print axioms QumV3.pinned_composite_release_requires
#print axioms QumV3.final_cap
#print axioms qum.v3.frame_spec
#print axioms qum.v3.publish_on_rejection
#print axioms qum.v3.publish_after_flush_error
#print axioms qum.v3.publish_after_success
#print axioms qum.v3.publish_after_commit_error
#print axioms qum.v3.finite_seal
#print axioms qum.v3.finite_open
#print axioms QumV3.open_sealed_records
#print axioms qum.envelope.select_key_spec
#print axioms QumV3.parse_encoded_header
#print axioms QumV3.parse_made_header
#print axioms QumV3.made_header_bound
#print axioms QumV3.open_made_header
#print axioms qum.envelope.scan_public_schedule
#print axioms QumV3.v2_dispatch
#print axioms QumV3.pinned_v2_dispatch
#print axioms QumV3.v3_dispatch
#print axioms QumV3.unlock_protected_seed
#print axioms qum.keys.wire.two_at_spec
#print axioms qum.keys.wire.four_at_spec
#print axioms qum.envelope.declared_header_bound
#print axioms qum.envelope.header_size_bound
#print axioms qum.v3.signed_message_spec
#print axioms qum.v3.composite_message_spec
#print axioms qum.v3.transcript_start_spec
#print axioms qum.v3.record_aad_spec
#print axioms qum.keys.wire.secret_parameters_admitted
#print axioms qum.keys.wire.secret_parameters_of_admitted
#print axioms qum.keys.wire.public_key_width
#print axioms qum.keys.wire.signature_width
#print axioms qum.v3.fill_fragmented
#print axioms qum.v3.exact_fragmented
#print axioms qum.v3.read_record_authenticated
#print axioms qum.v3.read_loop_refines
#print axioms qum.v3.read_records_refines
#print axioms qum.mldsa.verify_pure_spec

#print axioms qum.slhdsa.params_spec
#print axioms qum.slhdsa.wots_len_spec
#print axioms qum.slhdsa.xmss_sig_len_spec
#print axioms qum.slhdsa.fors_sig_len_spec
#print axioms qum.slhdsa.signature_len_spec
#print axioms qum.slhdsa.tree.word_bytes_spec
#print axioms qum.slhdsa.tree.address_spec
#print axioms qum.slhdsa.tree.hash_address_spec
#print axioms qum.slhdsa.tree.hash_pair_spec
#print axioms qum.slhdsa.tree.chain_spec
#print axioms qum.slhdsa.tree.wots_sk_spec
#print axioms qum.slhdsa.tree.base_2b_spec
#print axioms qum.slhdsa.tree.wots_digits_spec
#print axioms qum.slhdsa.tree.wots_pk_gen_spec
#print axioms qum.slhdsa.tree.wots_sign_spec
#print axioms qum.slhdsa.tree.wots_pk_from_sig_spec
#print axioms qum.slhdsa.tree.xmss_node_spec
#print axioms qum.slhdsa.tree.xmss_sign_spec
#print axioms qum.slhdsa.tree.xmss_pk_from_sig_spec
#print axioms qum.slhdsa.tree.auth_root_spec
#print axioms qum.slhdsa.tree.fors_sk_gen_spec
#print axioms qum.slhdsa.tree.fors_node_spec
#print axioms qum.slhdsa.tree.fors_sign_spec
#print axioms qum.slhdsa.tree.fors_pk_from_sig_spec
#print axioms qum.slhdsa.tree.ht_sign_spec
#print axioms qum.slhdsa.tree.ht_verify_spec
#print axioms qum.slhdsa.to_int_spec
#print axioms qum.slhdsa.digest_indices_spec
#print axioms qum.slhdsa.hash_message_internal_spec
#print axioms qum.slhdsa.slh_keygen_internal_spec
#print axioms qum.slhdsa.slh_sign_internal_spec
#print axioms qum.slhdsa.slh_verify_internal_spec
#print axioms qum.slhdsa.slh_keygen_internal_invalid_length
#print axioms qum.slhdsa.slh_sign_internal_invalid_length

-- Standalone salted FrodoKEM-1344-SHAKE.
#print axioms qum.frodokem.mac_spec
#print axioms qum.frodokem.dot_row_loop_spec
#print axioms qum.frodokem.dot_row_spec
#print axioms qum.frodokem.add_scaled_row_loop_spec
#print axioms qum.frodokem.add_scaled_row_spec
#print axioms qum.frodokem.encode_nibble_spec
#print axioms qum.frodokem.decode_nibble_spec
#print axioms qum.frodokem.decode_encode_nibble
#print axioms qum.frodokem.join_le_spec
#print axioms qum.frodokem.read_word_spec
#print axioms qum.frodokem.write_word_spec
#print axioms qum.frodokem.word_codec_roundtrips
#print axioms qum.frodokem.write_word_value_spec
#print axioms qum.frodokem.decode_spec
#print axioms qum.frodokem.pack_spec
#print axioms qum.frodokem.unpack_row_spec
#print axioms qum.frodokem.sample_word_spec
#print axioms qum.keccak.shake256_absorb_spec
#print axioms qum.keccak.shake256_read_block_spec
#print axioms qum.keccak.shake256_two_parts_spec
#print axioms qum.frodokem.noise_start_spec
#print axioms qum.frodokem.noise_word_spec
#print axioms qum.frodokem.generate_row_spec
#print axioms qum.frodokem.product_as_spec
#print axioms qum.frodokem.product_sa_prefix_spec
#print axioms qum.frodokem.product_sa_spec
#print axioms qum.frodokem.product_sb_prefix_spec
#print axioms qum.frodokem.product_sb_spec
#print axioms qum.frodokem.recover_product_spec
#print axioms qum.frodokem.matrix_diff_spec
#print axioms qum.frodokem.select_key_spec
#print axioms qum.frodokem.keygen_length_error
#print axioms qum.frodokem.encaps_length_error
#print axioms qum.frodokem.decaps_length_error
#print axioms qum.keccak.shake256_byte
#print axioms qum.frodokem.sample_matrix_spec
#print axioms qum.frodokem.pack_bytes_spec
#print axioms qum.frodokem.add_encoding_spec
#print axioms qum.frodokem.product_as_bytes_spec
#print axioms qum.frodokem.product_sa_matrix_spec
#print axioms qum.frodokem.product_sb_matrix_spec
#print axioms qum.frodokem.recover_product_matrix_spec
#print axioms qum.frodokem.select_key_bytes_spec
#print axioms qum.frodokem.keygen_internal_spec
#print axioms qum.frodokem.encaps_internal_spec
#print axioms qum.frodokem.decaps_internal_spec
