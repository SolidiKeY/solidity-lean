"""H3099: additive, explicit non-native H62 source-retention contracts.

A case number opts into an immutable, individually reviewed source/operation
binding below. Nothing runs. A direct kept driver is required at the post-root
consumer phase; an import, mention, receipt or arbitrary caller-selected input
is not a contract. No execution, pass, read-anchor, dependency, generated-output,
proof or runtime credit is granted. The frozen v1 forms are not modified.
"""
H62_LSDV2_SECTION = 'lean_source_data_inputs_v2'
H62_LSDV2_KIND = 'h62-lean-source-data-input-role-v2'
H62_LSDV2_PREFIX = 'h62-lean-source-data-v2:'
# Stable case numbers refer to the sorted H3099 337-path review set. Only
# accepted contracts enter this table; gaps are refusals, never implicit roles.
# Shared immutable provenance values are factored without dropping a pin,
# ordered binding, operation, conditional purpose, or source-retention limit.
H62_LSDV2_FRAMES = (('tests/h62/item1/infer-helpers/audit_helpers.py', '5986946334743f156726878f9aa1bdfa57a15886', 39),
 ('tests/h62/item1/infer-helpers/audit_helpers.py', '5986946334743f156726878f9aa1bdfa57a15886', 8),
 ('tests/h62/item1/infer-helpers/audit_helpers.py', '5986946334743f156726878f9aa1bdfa57a15886', 11),
 ('tests/h62/item1/infer-helpers/audit_helpers.py', '5986946334743f156726878f9aa1bdfa57a15886', 21),
 ('tests/h62/item1/infer-helpers/audit_helpers.py', '5986946334743f156726878f9aa1bdfa57a15886', 22),
 ('tests/h62/item1/infer-helpers/audit_helpers.py', '5986946334743f156726878f9aa1bdfa57a15886', 25),
 ('tests/h62/item1/infer-helpers/audit_helpers.py', '5986946334743f156726878f9aa1bdfa57a15886', 33),
 ('scripts/h62/item2/audit-calculus/acceptance.py', '675133d51e0202e01e5cf4532a26996debb4371e', 133),
 ('scripts/h62/item2/audit-calculus/acceptance.py', '675133d51e0202e01e5cf4532a26996debb4371e', 21),
 ('scripts/h62/item2/audit-calculus/acceptance.py', '675133d51e0202e01e5cf4532a26996debb4371e', 24),
 ('scripts/h62/item2/audit-calculus/acceptance.py', '675133d51e0202e01e5cf4532a26996debb4371e', 65),
 ('scripts/h62/item2/audit-calculus/acceptance.py', '675133d51e0202e01e5cf4532a26996debb4371e', 66),
 ('scripts/h62/item2/audit-calculus/acceptance.py', '675133d51e0202e01e5cf4532a26996debb4371e', 42),
 ('scripts/h62/item2/audit-calculus/acceptance.py', '675133d51e0202e01e5cf4532a26996debb4371e', 67),
 ('scripts/h62/item2/audit-calculus/acceptance.py', '675133d51e0202e01e5cf4532a26996debb4371e', 76),
 ('scripts/h62/item2/audit-calculus/receipts.py', '133d53e56e924f86609fa98451cac11e25d46632', 12),
 ('scripts/h62/item2/audit-calculus/receipts.py', '133d53e56e924f86609fa98451cac11e25d46632', 13),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 7),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 6),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 14),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 17),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 18),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 19),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 20),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 21),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 22),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 10),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 7),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 6),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 10),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 17),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 20),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 21),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 22),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 23),
 ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py', '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1', 24),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 15),
 ('scripts/h62/item2/audit-evm-compiler/enroll_audits.py', '7a462fe25eae9d68b8b6c6d33bb75845eda0d760', 13),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 136),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 11),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 106),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 107),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 110),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 42),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 43),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 44),
 ('scripts/h62/item2/audit-g25-scalar-lowering/bounded_lean.py', 'cd95f2471fa6e6899855aabeb738fde3d0338e8b', 62),
 ('scripts/h62/item2/audit-g25-scalar-lowering/bounded_lean.py', 'cd95f2471fa6e6899855aabeb738fde3d0338e8b', 67),
 ('scripts/h62/item2/audit-g25-scalar-lowering/bounded_lean.py', 'cd95f2471fa6e6899855aabeb738fde3d0338e8b', 72),
 ('scripts/h62/item2/audit-g25-scalar-lowering/bounded_lean.py', 'cd95f2471fa6e6899855aabeb738fde3d0338e8b', 74),
 ('scripts/h62/item2/audit-g25-scalar-lowering/bounded_lean.py', 'cd95f2471fa6e6899855aabeb738fde3d0338e8b', 76),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 45),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 46),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 47),
 ('scripts/h62/item2/audit-g25-scalar-lowering/verify_census.py', 'bce7b484601c644bd822f05e2f4d95e62b2ff790', 49),
 ('scripts/h62/item2/audit-g25-scalar-lowering/generate_success_axioms.py',
  '19479111191791e56fd0b9f35ac690b44a7e4113',
  20),
 ('scripts/h62/item2/audit-g25-scalar-lowering/generate_success_axioms.py',
  '19479111191791e56fd0b9f35ac690b44a7e4113',
  7),
 ('scripts/h62/item2/audit-g25-scalar-lowering/generate_success_axioms.py',
  '19479111191791e56fd0b9f35ac690b44a7e4113',
  8),
 ('scripts/h62/item2/audit-g25-scalar-lowering/generate_success_axioms.py',
  '19479111191791e56fd0b9f35ac690b44a7e4113',
  9),
 ('scripts/h62/item2/audit-g25-scalar-lowering/generate_success_axioms.py',
  '19479111191791e56fd0b9f35ac690b44a7e4113',
  11),
 ('scripts/h62/item2/audit-g25-scalar-lowering/generate_success_axioms.py',
  '19479111191791e56fd0b9f35ac690b44a7e4113',
  12),
 ('scripts/h62/item2/audit-g25-scalar-lowering/generate_success_axioms.py',
  '19479111191791e56fd0b9f35ac690b44a7e4113',
  13),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 1),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 2),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 3),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 4),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 5),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 6),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 7),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 8),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 9),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 10),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 11),
 ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentByteConstantsWitnesses.lean',
  '6c684e3d9ba64210cb5932c6a98e48b106f2ca4b',
  2),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 12),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 13),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 14),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 15),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 16),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 17),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 18),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 19),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 20),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 21),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 22),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 23),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 24),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 25),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 26),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 27),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 28),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 29),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 30),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 31),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 32),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 33),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 34),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 35),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 36),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 37),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 38),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 39),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 40),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 41),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 42),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 43),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 44),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 45),
 ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean', 'c140441ecc7f1389ba5aef2706d5a9896b0c5d09', 46),
 ('scripts/h62/item2/audit-g25-scalar-lowering/success_evidence.py', 'b0a9f7dfea29257e4b070330a57b83a0921fc3c5', 38),
 ('scripts/h62/item2/audit-g25-scalar-lowering/success_evidence.py', 'b0a9f7dfea29257e4b070330a57b83a0921fc3c5', 9),
 ('scripts/h62/item2/audit-g25-scalar-lowering/success_evidence.py', 'b0a9f7dfea29257e4b070330a57b83a0921fc3c5', 10),
 ('scripts/h62/item2/audit-g25-scalar-lowering/success_evidence.py', 'b0a9f7dfea29257e4b070330a57b83a0921fc3c5', 11),
 ('scripts/h62/item2/audit-g25-scalar-lowering/success_evidence.py', 'b0a9f7dfea29257e4b070330a57b83a0921fc3c5', 14),
 ('scripts/h62/item2/audit-g25-scalar-lowering/success_evidence.py', 'b0a9f7dfea29257e4b070330a57b83a0921fc3c5', 17),
 ('scripts/h62/item2/audit-g25-scalar-lowering/success_evidence.py', 'b0a9f7dfea29257e4b070330a57b83a0921fc3c5', 18),
 ('scripts/h62/item2/audit-g25-scalar-lowering/success_evidence.py', 'b0a9f7dfea29257e4b070330a57b83a0921fc3c5', 19),
 ('tests/h62/item2/audit-g25-scalar-lowering/KernelCensus.lean', 'eb097958c560258c4ae37cc3851fc4b890fb9299', 1),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 134),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 4),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 6),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 9),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 21),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 24),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 26),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 47),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 62),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 63),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 69),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 135),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 70),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 80),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 88),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 81),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 79),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 74),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 77),
 ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 89),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 77),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 27),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 28),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 29),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 30),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 32),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 43),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 44),
 ('tests/h62/item2/audit-v08-adapters/witness-ledger.json', '3f7d4ace31ef35d8b29f544445b28708d4a773d0', 12),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 52),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 6),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 11),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 12),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 14),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 15),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 19),
 ('tests/h62/item2/audit-v08-adapters/local-guard-ledger.json', '34e5b1ccef4f79ac50c45cc0b73121e6a5f83a17', 7),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 13),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 15),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 20),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 21),
 ('tests/h62/item2/audit-v08-adapters/local-guard-ledger.json', '34e5b1ccef4f79ac50c45cc0b73121e6a5f83a17', 16),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 25),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 26),
 ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py', '7de014d46dbeae200c3b5af3576889c662457e19', 27),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 26),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 31),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 35),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 36),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 14),
 ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py', 'd77e06ae0548ee86b3320f816a87d34706992965', 12),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 111),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 18),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 19),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 50),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 51),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 52),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 54),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 58),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 78),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 80),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 81),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 82),
 ('scripts/h62/item2/audit-v10-storage/witness_registry.py', '75ecaeaa3b590a3931a59bf6d718d5c1193b55d2', 107),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 126),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 70),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 96),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 83),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 90),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 92),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 24),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 25),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 6),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 7),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 19),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 9),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 10),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 11),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 14),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 8),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 20),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 45),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 17),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 16),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 71),
 ('scripts/h62/item2/audit-yul/record_resume.py', '9e72beae24d232acfe5ec951b2879240039b0f98', 103),
 ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 48),
 ('scripts/h62/item4/generic-primitive-packets/accept.py', '185095cfd5358aee08b5060a29df36761ad01a39', 60),
 ('scripts/h62/item4/generic-primitive-packets/accept.py', '185095cfd5358aee08b5060a29df36761ad01a39', 7),
 ('scripts/h62/item4/generic-primitive-packets/census.py', 'b0fb98dc45a4c67706c710f9fe40f4ac9184d6ce', 17),
 ('scripts/h62/item4/generic-primitive-packets/accept.py', '185095cfd5358aee08b5060a29df36761ad01a39', 38),
 ('scripts/h62/item4/generic-primitive-packets/accept.py', '185095cfd5358aee08b5060a29df36761ad01a39', 40),
 ('scripts/h62/item4/generic-primitive-packets/accept.py', '185095cfd5358aee08b5060a29df36761ad01a39', 41),
 ('scripts/h62/item4/generic-primitive-packets/accept.py', '185095cfd5358aee08b5060a29df36761ad01a39', 47),
 ('scripts/h62/item4/generic-structuredflow/accept.py', 'fc0b06fef2af5c7db8bf451b5b61ae7314ff3343', 64),
 ('scripts/h62/item4/generic-structuredflow/accept.py', 'fc0b06fef2af5c7db8bf451b5b61ae7314ff3343', 10),
 ('scripts/h62/item4/generic-structuredflow/census.py', '2aff91f0bd5f25a86039795f95132cb33c198d99', 15),
 ('scripts/h62/item4/generic-structuredflow/accept.py', 'fc0b06fef2af5c7db8bf451b5b61ae7314ff3343', 48),
 ('scripts/h62/item4/generic-structuredflow/accept.py', 'fc0b06fef2af5c7db8bf451b5b61ae7314ff3343', 49),
 ('scripts/h62/item4/generic-structuredflow/accept.py', 'fc0b06fef2af5c7db8bf451b5b61ae7314ff3343', 51),
 ('scripts/h62/item4/generic-structuredflow/accept.py', 'fc0b06fef2af5c7db8bf451b5b61ae7314ff3343', 56),
 ('scripts/h62/item4/generic-yul-views/correspondence.py', '089d93d31071ff96405e44d89a6dad7447c145fe', 167),
 ('scripts/h62/item4/generic-yul-views/correspondence.py', '089d93d31071ff96405e44d89a6dad7447c145fe', 144),
 ('scripts/h62/item4/generic-yul-views/correspondence.py', '089d93d31071ff96405e44d89a6dad7447c145fe', 146),
 ('scripts/h62/item4/generic-yul-views/correspondence.py', '089d93d31071ff96405e44d89a6dad7447c145fe', 147),
 ('scripts/h62/item4/generic-yul-views/correspondence.py', '089d93d31071ff96405e44d89a6dad7447c145fe', 155),
 ('scripts/h62/item4/generic-yul-views/correspondence.py', '089d93d31071ff96405e44d89a6dad7447c145fe', 156),
 ('scripts/h62/item6/migrate-examples/prepare-probe.py', 'c7ab7ce45015768b40ba9e708c383b1a0bab0b67', 4),
 ('scripts/h62/item6/migrate-examples/prepare-probe.py', 'c7ab7ce45015768b40ba9e708c383b1a0bab0b67', 5),
 ('scripts/h62/item6/migrate-examples/prepare-probe.py', 'c7ab7ce45015768b40ba9e708c383b1a0bab0b67', 6),
 ('scripts/h62/item6/migrate-examples/prepare-probe.py', 'c7ab7ce45015768b40ba9e708c383b1a0bab0b67', 7),
 ('scripts/h62/item6/migrate-examples/prepare-probe.py', 'c7ab7ce45015768b40ba9e708c383b1a0bab0b67', 8),
 ('scripts/h62/item6/migrate-examples/prepare-probe.py', 'c7ab7ce45015768b40ba9e708c383b1a0bab0b67', 21),
 ('scripts/h62/item6/migrate-language/negative-control.py', 'cd981fba14e7f617cc33a38bc73f1c806d5021bb', 7),
 ('scripts/h62/item6/migrate-language/negative-control.py', 'cd981fba14e7f617cc33a38bc73f1c806d5021bb', 8),
 ('scripts/h62/item6/migrate-language/negative-control.py', 'cd981fba14e7f617cc33a38bc73f1c806d5021bb', 9),
 ('scripts/h62/item6/migrate-language/negative-control.py', 'cd981fba14e7f617cc33a38bc73f1c806d5021bb', 10),
 ('scripts/h62/item6/migrate-language/negative-control.py', 'cd981fba14e7f617cc33a38bc73f1c806d5021bb', 11),
 ('scripts/h62/item6/migrate-language/negative-control.py', 'cd981fba14e7f617cc33a38bc73f1c806d5021bb', 12),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 15),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 8),
 ('scripts/h62/item6/migrate-sortcheck/census.py', '7a4f415a4f4351b7a1acbc59f058838f4e2b3bf0', 6),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 25),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 27),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 28),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 30),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 16),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 17),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 18),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 20),
 ('scripts/h62/item6/migrate-sortcheck/parser-interfaces.py', 'a27223883378a4536a2a5861d369c5435c232303', 23),
 ('scripts/h62/item6/migrate-sortcheck/fixture.py', '6ce42f6bba4bebfa89c34dc0eb685dfd7114ea60', 12),
 ('scripts/h62/item6/migrate-sortcheck/fixture.py', '6ce42f6bba4bebfa89c34dc0eb685dfd7114ea60', 9),
 ('scripts/h62/item6/migrate-sortcheck/fixture.py', '6ce42f6bba4bebfa89c34dc0eb685dfd7114ea60', 20),
 ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py', '15d3c97cded1c7dc804ff8503d9e83e95d263069', 37),
 ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py', '15d3c97cded1c7dc804ff8503d9e83e95d263069', 4),
 ('scripts/h62/item6/migrate-storage/census.py', '59a40b765bb4ac3b6ff55ba6c03091889f209700', 7),
 ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py', '15d3c97cded1c7dc804ff8503d9e83e95d263069', 12),
 ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py', '15d3c97cded1c7dc804ff8503d9e83e95d263069', 13),
 ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py', '15d3c97cded1c7dc804ff8503d9e83e95d263069', 21),
 ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py', '15d3c97cded1c7dc804ff8503d9e83e95d263069', 23),
 ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py', '15d3c97cded1c7dc804ff8503d9e83e95d263069', 24),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 65),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 10),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 8),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 23),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 24),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 26),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 28),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 29),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 31),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 32),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 33),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 35),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 37),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 38),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 39),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 41),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 43),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 48),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 49),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 53),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 54),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 58),
 ('scripts/h55/module-times/changed_candidate_controls.py', '70a7375dfdc81d9e62b794b0217b58ecd25aacc6', 64))

H62_LSDV2_OPERATIONS = ('infer-helper-authored-source-generation-input',
 'calculus-fixed-witness-source-receipt-read',
 'evm-fixed-audit-source-enrollment-read',
 'evm-fixed-source-manifest-sha256',
 'g25-fixed-default-receipt-dependency-source-fingerprint',
 'g25-fixed-axiom-query-generation-source-read',
 'g25-authored-axiom-command-census-read',
 'precompile-fixed-proof-source-receipt-input-hash',
 'v08-fixed-ledger-witness-source-read',
 'v08-required-fixed-ledger-census-source-hash',
 'ledger-fixture-axiom-control-source-text',
 'mandatory-literal-census-source-key-digest',
 'bounded-witness-directory-content-match',
 'literal-resume-witness-source-digest',
 'literal-cwd-witness-source-digest',
 'literal-subfixture-operand-table-read',
 'literal-helper-shortcut-scan-and-digest',
 'repo-argument-lexical-fixture-correspondence-read',
 'literal-interface-template-to-negative-probe',
 'literal-decide-fixture-negative-template-read',
 'compat-source-constructor-template-read',
 'source-mode-interface-template-read',
 'literal-parser-cases-experiment-copy',
 'bounded-storage-fixture-source-copy',
 'finite-whitelist-drift-row-source-sha256')

H62_LSDV2_PURPOSES = ('Conditional source-data retention for --output configured outside this checkout. The literal two-file input loop '
 'reads source text/hash and incorporates it into an external axiom-query probe; the probe is not claimed compiled. '
 'Existing guards and external prerequisites remain mandatory; no invocation, execution, passing validation, '
 'native/compiler, proof, read-anchor, helper/import or output credit.',
 'Conditional source-data retention for this checkout and configured external --evidence with required exact '
 'compile/receipt artifacts. The bounded literal *Witnesses.lean loop selects this file and verifies exact source '
 'hashes, then parses its verification requests. Source retention does not establish any receipt or proof as valid. '
 'Existing guards and external prerequisites remain mandatory; no invocation, execution, passing validation, '
 'native/compiler, proof, read-anchor, helper/import or output credit.',
 'Conditional source-data retention for this checkout, --copy-selectors-only and configured source/evidence/output '
 'arguments. The finite authored module case list constructs this exact source path and parses its audit commands into '
 'the enrollment ledger; successful final receipts remain required and unasserted. Existing guards and external '
 'prerequisites remain mandatory; no invocation, execution, passing validation, native/compiler, proof, read-anchor, '
 'helper/import or output credit.',
 'Conditional source-data retention for this checkout, default case list with no selector-only switch and configured '
 'source/evidence/output arguments. The finite authored module case list constructs this exact source path and parses '
 'its audit commands into the enrollment ledger; successful final receipts remain required and unasserted. Existing '
 'guards and external prerequisites remain mandatory; no invocation, execution, passing validation, native/compiler, '
 'proof, read-anchor, helper/import or output credit.',
 'Conditional source-data retention for this checkout and configured external evidence/output/archive; this fixed '
 'source-list member. This literal bounded source member is hashed into the integrity manifest. Optional supplement '
 'entries do not authorize any other candidate; generation is not proof replay. Existing guards and external '
 'prerequisites remain mandatory; no invocation, execution, passing validation, native/compiler, proof, read-anchor, '
 'helper/import or output credit.',
 'Conditional source-data retention for this checkout, --loop-selectors-only and configured source/evidence/output '
 'arguments. The finite authored module case list constructs this exact source path and parses its audit commands into '
 'the enrollment ledger; successful final receipts remain required and unasserted. Existing guards and external '
 'prerequisites remain mandatory; no invocation, execution, passing validation, native/compiler, proof, read-anchor, '
 'helper/import or output credit.',
 'Conditional source-data retention for this checkout, --selectors-only and configured source/evidence/output '
 'arguments. The finite authored module case list constructs this exact source path and parses its audit commands into '
 'the enrollment ledger; successful final receipts remain required and unasserted. Existing guards and external '
 'prerequisites remain mandatory; no invocation, execution, passing validation, native/compiler, proof, read-anchor, '
 'helper/import or output credit.',
 'Conditional source-data retention for this checkout with --verification/--kernel/--cache/--toolchain and other '
 'required arguments; unchanged default AllWitnesses/KernelCensus roots. The fixed verifier defaults and pinned '
 'concrete header chain select this file as source data for receipt fingerprints. This is actual read/hash provenance, '
 'not a native/import/helper or passing-receipt claim. Existing guards and external prerequisites remain mandatory; no '
 'invocation, execution, passing validation, native/compiler, proof, read-anchor, helper/import or output credit.',
 'Conditional source-data retention for cwd at this checkout; fixed five-input generation/check configuration. The '
 'finite authored module list reads theorem names from this input and emits axiom-query text. This target is an input, '
 'not the generated SuccessAxioms output; no query execution or proof credit. Existing guards and external '
 'prerequisites remain mandatory; no invocation, execution, passing validation, native/compiler, proof, read-anchor, '
 'helper/import or output credit.',
 'Conditional source-data retention for cwd at this checkout with required external receipt/evidence prerequisites. '
 'This source is independently parsed for its #print axioms command sequence and compared against exact theorem names. '
 'It is not retained merely as the generator own check-mode output. Existing guards and external prerequisites remain '
 'mandatory; no invocation, execution, passing validation, native/compiler, proof, read-anchor, helper/import or '
 'output credit.',
 'Conditional source-data retention for this checkout and configured --evidence with original frozen-source/tool/exact '
 'receipt prerequisites. The explicit proof-file call/list passes this exact authored source to '
 'valid_receipt/core_inputs for source bytes and import-text hashes. This independent receipt input is not merely '
 'generated-output comparison; no receipt validity, native run or proof credit is granted. Existing guards and '
 'external prerequisites remain mandatory; no invocation, execution, passing validation, native/compiler, proof, '
 'read-anchor, helper/import or output credit.',
 'Conditional source-data retention for --repo selects this checkout with required census/run/census-run/out arguments '
 'and receipt guards. The unchanged authored ledger fixes this exact witness path; acceptance reads its guard text and '
 'requires matching run/source membership. Caller source manifests do not grant any additional candidate. Existing '
 'guards and external prerequisites remain mandatory; no invocation, execution, passing validation, native/compiler, '
 'proof, read-anchor, helper/import or output credit.',
 'Conditional source-data retention for --repo selects this checkout with required run/census-run manifests containing '
 'the mandatory fixed ledger fixture. The pinned ledger fixes this census fixture and acceptance requires its '
 'source-manifest membership/terminal command; checked_run hashes that mandatory source. Generic optional manifest '
 'members are not enrolled. Existing guards and external prerequisites remain mandatory; no invocation, execution, '
 'passing validation, native/compiler, proof, read-anchor, helper/import or output credit.',
 'Read the exact committed local-guard ledger fixture field as text for axiom-control cardinality/name checks; this is '
 'a content-consumer contract, not proof acceptance. Conditional on selecting this checkout, the stated mode/default, '
 'and all existing guards/external prerequisites. Source-retention only; no invocation, execution, pass, read-anchor, '
 'dependency, helper, import, generated-output, proof or runtime credit.',
 'Read and hash the compulsory literal ResourceStatementCensus source member of the census-run source manifest; the '
 'unchanged verifier requires this exact key and terminal command. This contract admits only that fixed mandatory key, '
 'never arbitrary optional external source-map members or the truth of any receipt. Conditional on selecting this '
 'checkout, the stated mode/default, and all existing guards/external prerequisites. Source-retention only; no '
 'invocation, execution, pass, read-anchor, dependency, helper, import, generated-output, proof or runtime credit.',
 'Read this exact-directory .lean member as source text while resolving a committed witness-map namespace/theorem '
 'identity; the scoped glob and text matcher are the actual consumer. No source import, chosen theorem, receipt truth '
 'or native check is inferred. Conditional on selecting this checkout, the stated mode/default, and all existing '
 'guards/external prerequisites. Source-retention only; no invocation, execution, pass, read-anchor, dependency, '
 'helper, import, generated-output, proof or runtime credit.',
 'Hash the literal witness module argument of the fixed resumed-record call for source-bound registry metadata, after '
 'unchanged external-census/log guards. No recorded proof result or native invocation is promoted. Conditional on '
 'selecting this checkout, the stated mode/default, and all existing guards/external prerequisites. Source-retention '
 'only; no invocation, execution, pass, read-anchor, dependency, helper, import, generated-output, proof or runtime '
 'credit.',
 'Hash the literal cwd-relative witness source selected by gate(source, directory) and compare its digest with the '
 'selected archived receipt. External receipt identity, execution and proof outcome remain unverified by this '
 'retention role. Conditional on selecting this checkout, the stated mode/default, and all existing guards/external '
 'prerequisites. Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, '
 'generated-output, proof or runtime credit.',
 'Read the fixed SubFixtures source as an independent seven-row operand-table acceptance input and compare selected '
 'values with original census observations; not a generator output-equality check or semantic/native theorem. '
 'Conditional on selecting this checkout, the stated mode/default, and all existing guards/external prerequisites. '
 'Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, generated-output, '
 'proof or runtime credit.',
 'Read the fixed GenericMapped source for explicit forbidden-shortcut/budget-token rejection and source digest in a '
 'separate acceptance program. This does not certify helper compilation or proof/semantic/performance acceptance. '
 'Conditional on selecting this checkout, the stated mode/default, and all existing guards/external prerequisites. '
 'Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, generated-output, '
 'proof or runtime credit.',
 'Read the fixed Fixtures source under the selected repository for its constrained lexical theorem-type correspondence '
 'check against the original source. No generic source enumeration, native check or kernel equivalence credit. '
 'Conditional on selecting this checkout, the stated mode/default, and all existing guards/external prerequisites. '
 'Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, generated-output, '
 'proof or runtime credit.',
 'Read the fixed InterfaceDump source as the template of an isolated stdlib-only serializer probe, remove its one '
 'registered import and inject explicit negative controls. Output generation is not output retention or execution '
 'credit. Conditional on selecting this checkout, the stated mode/default, and all existing guards/external '
 'prerequisites. Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, '
 'generated-output, proof or runtime credit.',
 'Read the fixed DecideFixture as the input to an isolated historical simplification negative-control generator, '
 'require one exact replacement marker and emit the transformed source. No generated source or expected version result '
 'is validated. Conditional on selecting this checkout, the stated mode/default, and all existing guards/external '
 'prerequisites. Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, '
 'generated-output, proof or runtime credit.',
 'In compat-source mode, read the literal ConstructorTags source as a template for a private compatibility experiment, '
 'optionally injecting unchanged reviewed aliases. Conditional source data only, not an import or native call. '
 'Conditional on selecting this checkout, the stated mode/default, and all existing guards/external prerequisites. '
 'Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, generated-output, '
 'proof or runtime credit.',
 'In source mode, read the literal Interfaces source and remove exactly the excluded import/expected module to '
 'generate a partial capture template. No generated-output equality, native, or full-scope acceptance credit. '
 'Conditional on selecting this checkout, the stated mode/default, and all existing guards/external prerequisites. '
 'Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, generated-output, '
 'proof or runtime credit.',
 'Copy bytes from the exact ParserCases source into the explicitly off-Git parser migration experiment. Existing '
 'output/refusal guards remain; no emitted-file or native-check credit. Conditional on selecting this checkout, the '
 'stated mode/default, and all existing guards/external prerequisites. Source-retention only; no invocation, '
 'execution, pass, read-anchor, dependency, helper, import, generated-output, proof or runtime credit.',
 'Read and copy this explicitly named two-member storage fixture list into an off-checkout owner-overlay source tree, '
 'with exact original-input digests. Does not infer execution/application/native validation of the copied tests or '
 'overlay. Conditional on selecting this checkout, the stated mode/default, and all existing guards/external '
 'prerequisites. Source-retention only; no invocation, execution, pass, read-anchor, dependency, helper, import, '
 'generated-output, proof or runtime credit.',
 'Conditional on invoking this checkout with one external DRIFT.json argument whose rows include this exact literal '
 'ROLES-whitelisted path, state changed-candidate-review, and matching SHA256, read the regular non-symlink source '
 'bytes to reject a changed drift snapshot. The finite committed two-path whitelist bounds the source independently of '
 'caller data; other paths are ignored. Duplicate/state/path/regularity/snapshot guards remain mandatory. '
 'Source-retention only; no demonstrated invocation, execution, pass, read-anchor, dependency, helper, import, '
 'generated-output, proof, native or runtime credit; historical Lean-driver metadata and expected_outcome are not '
 'accepted execution evidence.')

H62_LSDV2_CASES = {4: ('tests/h62/item1/evm-lemmas/LocationFixture.lean',
     '28198a9cc5e6e7457ae7b0c702e1ba6650203bb5',
     260,
     (261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282),
     24,
     27),
 6: ('tests/h62/item1/infer-helpers/CompletenessCompatibility.lean',
     'c30026f2a3ba3f11436137a5331672245f595b8d',
     0,
     (1, 2, 3, 4, 5, 6),
     0,
     0),
 14: ('tests/h62/item2/audit-calculus/CreationAdditionalWitnesses.lean',
      '5fc9bc07ad485196af62f4b9d46bc06ff319974f',
      7,
      (8, 9, 10, 11, 12, 13, 14, 15, 16),
      1,
      1),
 15: ('tests/h62/item2/audit-calculus/CreationWitnesses.lean',
      '267ab9360750bbcfc52d36e5008b26670bf7c406',
      7,
      (8, 9, 10, 11, 12, 13, 14, 15, 16),
      1,
      1),
 19: ('tests/h62/item2/audit-calculus/FailureAdditionalWitnesses.lean',
      '8536be5dfd3dd8701e84414770c8165fbbf276e3',
      7,
      (8, 9, 10, 11, 12, 13, 14, 15, 16),
      1,
      1),
 20: ('tests/h62/item2/audit-calculus/FailureWitnesses.lean',
      '3d1852f3fe3582010b7bf20eed537a19c2ef35f4',
      7,
      (8, 9, 10, 11, 12, 13, 14, 15, 16),
      1,
      1),
 21: ('tests/h62/item2/audit-calculus/JoinWalkWitnesses.lean',
      '89c19ca459859a7a17efd59cac1ee95a0c592519',
      7,
      (8, 9, 10, 11, 12, 13, 14, 15, 16),
      1,
      1),
 23: ('tests/h62/item2/audit-calculus/ScopeWitnesses.lean',
      '422f94faae983f5c3168128c2571fa10448b82d3',
      7,
      (8, 9, 10, 11, 12, 13, 14, 15, 16),
      1,
      1),
 24: ('tests/h62/item2/audit-calculus/StaticTransportWitnesses.lean',
      '1519da0e09c406e45ac14abf6c8a11b916280ac1',
      7,
      (8, 9, 10, 11, 12, 13, 14, 15, 16),
      1,
      1),
 27: ('tests/h62/item2/audit-evm-compiler/CopySelectorAudit.lean',
      '67d88cb3cdf9df6c8f36279d92274f3eb7ab527b',
      17,
      (18, 17, 19, 20, 21, 22, 23, 24, 25),
      2,
      2),
 29: ('tests/h62/item2/audit-evm-compiler/EntryAudit.lean',
      '43793be1eff4266a26c21c518ff74b1740ac8cac',
      17,
      (18, 17, 26, 20, 21, 22, 23, 24, 25),
      2,
      3),
 31: ('tests/h62/item2/audit-evm-compiler/IntentionalAudit.lean',
      'de0ee85fd0396bbaf5fd7f2754e5f5e40ed13c84',
      27,
      (28, 27, 29, 30, 31, 32, 33, 34, 35),
      3,
      4),
 34: ('tests/h62/item2/audit-evm-compiler/JumpdestAudit.lean',
      '6b287bc6fd29f36501639dee8111f200b3ff8c02',
      27,
      (28, 27, 29, 30, 31, 32, 33, 34, 35),
      3,
      4),
 35: ('tests/h62/item2/audit-evm-compiler/LoopSelectorAudit.lean',
      'c57143328a355b2835c2e8ee61832578ad6f4000',
      17,
      (18, 17, 36, 20, 21, 22, 23, 24, 25),
      2,
      5),
 36: ('tests/h62/item2/audit-evm-compiler/OpcodeAudit.lean',
      'a8dd9bb78993a1285ce698a3ed2799bf9a4522f4',
      27,
      (28, 27, 29, 30, 31, 32, 33, 34, 35),
      3,
      4),
 37: ('tests/h62/item2/audit-evm-compiler/RefutationAudit.lean',
      'e8d342cb2ba3550520d132d86f2e2c0645f93ecf',
      17,
      (18, 17, 26, 20, 21, 22, 23, 24, 25),
      2,
      3),
 38: ('tests/h62/item2/audit-evm-compiler/SelectorAudit.lean',
      '2a13987e923035cdfa3473d6ffa87a9783eed5da',
      17,
      (18, 17, 37, 20, 21, 22, 23, 24, 25),
      2,
      6),
 40: ('tests/h62/item2/audit-g25-scalar-lowering/AllWitnesses.lean',
      'c140441ecc7f1389ba5aef2706d5a9896b0c5d09',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54),
      4,
      7),
 41: ('tests/h62/item2/audit-g25-scalar-lowering/BoundaryVectors.lean',
      '2e094196e9a137fc2fcae07d78a9decd34104b71',
      55,
      (56, 57, 58, 59, 60, 61),
      5,
      8),
 42: ('tests/h62/item2/audit-g25-scalar-lowering/ClosedTotality.lean',
      '0c36536568620ccc609860df93a7341202016f19',
      55,
      (56, 57, 58, 59, 60, 61),
      5,
      8),
 43: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentByteConstantsWitnesses.lean',
      '6c684e3d9ba64210cb5932c6a98e48b106f2ca4b',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 62, 51, 52, 53, 54),
      4,
      7),
 44: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentCompositionChecksWitnesses.lean',
      '6bc8c94b1d10745f745cd0d3eca7fd9318b8143a',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 63, 51, 52, 53, 54),
      4,
      7),
 45: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentCompositionWitnesses.lean',
      'b576478949b97ed351be75b7ce7eff840aed3a74',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 64, 51, 52, 53, 54),
      4,
      7),
 46: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentCryptoChecksWitnesses.lean',
      '5c05409166b28b3924515d1f973faf6e103a64e0',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 65, 51, 52, 53, 54),
      4,
      7),
 47: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentCryptoWitnesses.lean',
      'd5d2489296e4b9c80e3e46ce752a1678dbc11e49',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 66, 51, 52, 53, 54),
      4,
      7),
 48: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentFramesWitnesses.lean',
      '7bef2ae621e6246c65d9a153367d2a742a61d705',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 67, 51, 52, 53, 54),
      4,
      7),
 49: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentMetadataChecksWitnesses.lean',
      '38fcc7976e6ea30ec915154fdc01ba75c5aa6e2f',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 68, 51, 52, 53, 54),
      4,
      7),
 50: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentMetadataWitnesses.lean',
      '31716dd1360749244541fa1bc1fef9a5ba3517bd',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 69, 51, 52, 53, 54),
      4,
      7),
 51: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentNamespaceWitnesses.lean',
      '05699be9f067246283ce1109e4e26655c2245293',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 70, 51, 52, 53, 54),
      4,
      7),
 52: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentObservationsChecksWitnesses.lean',
      '0db280fd89d1a0751ca4f25a8ec06e6052649953',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 71, 51, 52, 53, 54),
      4,
      7),
 53: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentObservationsWitnesses.lean',
      'a871907781fb67f0378f9c47861050cac4ee787a',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 72, 51, 52, 53, 54),
      4,
      7),
 54: ('tests/h62/item2/audit-g25-scalar-lowering/EnvironmentTotality.lean',
      '57f13ff88990be7874738d2f2259f32ec9430c9c',
      55,
      (56, 57, 58, 59, 60, 61),
      5,
      8),
 55: ('tests/h62/item2/audit-g25-scalar-lowering/Fixtures.lean',
      '3dcb6d2a9f832c478c7cb044cd4c3f22c76327b7',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 62, 73, 51, 52, 53, 54),
      4,
      7),
 56: ('tests/h62/item2/audit-g25-scalar-lowering/KernelCensus.lean',
      'eb097958c560258c4ae37cc3851fc4b890fb9299',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54),
      4,
      7),
 57: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarArithmeticWidthsWitnesses.lean',
      '8258c2e9df0962ac3cfb0b5a88c6cef1020a8e3e',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 74, 51, 52, 53, 54),
      4,
      7),
 58: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarBitwiseWitnesses.lean',
      '870932d7648232359459959bfa962fca2434cbbe',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 75, 51, 52, 53, 54),
      4,
      7),
 59: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarCapacityWitnesses.lean',
      '19e56a4af662980ed654f04695b69b39c5b12ce1',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 76, 51, 52, 53, 54),
      4,
      7),
 60: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarCastChainsWitnesses.lean',
      '769dbcb57a8c184bc082bd1c7e6d3dfa402d5216',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 77, 51, 52, 53, 54),
      4,
      7),
 61: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarCastsWitnesses.lean',
      '10cac1091e6ed3242c3ec53ca872c3a492461169',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 78, 51, 52, 53, 54),
      4,
      7),
 62: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarCheckedWitnesses.lean',
      'b342c597e27904013d1f1278d0ac8ec5ec8d42d3',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 79, 51, 52, 53, 54),
      4,
      7),
 63: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarCombinationsWitnesses.lean',
      'c079ba725289b08ffbfdfa3580c29301d12a1b79',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 80, 51, 52, 53, 54),
      4,
      7),
 64: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarComparisonsWitnesses.lean',
      '8347f8f478debb528c9011f8e9749ef7f49b9675',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 81, 51, 52, 53, 54),
      4,
      7),
 65: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarCompositionWitnesses.lean',
      '21f4a5a5d5c4cc8aa50b797d5bef9ac8f985f995',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 82, 51, 52, 53, 54),
      4,
      7),
 66: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarDivisionWitnesses.lean',
      '9cae37348ca154185a98ff38a8f2027520be2dce',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 83, 51, 52, 53, 54),
      4,
      7),
 67: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarFixedBytesWitnesses.lean',
      'a172b351fc604128757f3502f56c3aff5b8b5e05',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 84, 51, 52, 53, 54),
      4,
      7),
 68: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarGuardsWitnesses.lean',
      'dedae05d27131345e1d8a564aa3376bfa2711828',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 85, 51, 52, 53, 54),
      4,
      7),
 69: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarHeightsWitnesses.lean',
      '1bc30ad654a854dd3a875ac3e2768e2d02d56777',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 86, 51, 52, 53, 54),
      4,
      7),
 70: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarModularWitnesses.lean',
      'e20aa30442c4d177ab36faf2587af5a74600beeb',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 87, 51, 52, 53, 54),
      4,
      7),
 71: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarNegationWitnesses.lean',
      'd67bffcf62307ee95341862bb12f46eb38cf1bfb',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 88, 51, 52, 53, 54),
      4,
      7),
 72: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarPowerBoundsWitnesses.lean',
      'c292ceaefb31b167a207e8b1e66bd58e4aa43373',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 89, 51, 52, 53, 54),
      4,
      7),
 73: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarPowerGuardWitnesses.lean',
      '078d3eec5ccc57ced86c400f43b4d8f9b446fcdb',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 90, 51, 52, 53, 54),
      4,
      7),
 74: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSelectWitnesses.lean',
      '6c1261895924bb61073580ea38b26b7410a96faa',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 91, 51, 52, 53, 54),
      4,
      7),
 75: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarShiftsWitnesses.lean',
      '76b6845fb6b107154f753d549a059f11cc0a8167',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 92, 51, 52, 53, 54),
      4,
      7),
 76: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedBitsWitnesses.lean',
      '260b14a6b31e99788b05f94ef7d45e5e07f73080',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 93, 51, 52, 53, 54),
      4,
      7),
 77: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedCheckedWitnesses.lean',
      '513b19e68753969a2f9401f2024dd47693994293',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 94, 51, 52, 53, 54),
      4,
      7),
 78: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedDivisionWitnesses.lean',
      '590919cea5e852ac222f0e0c6f3ec2b38766f790',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 95, 51, 52, 53, 54),
      4,
      7),
 79: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedGuardsWitnesses.lean',
      '8c97b099b4f121301830db50958657994284669b',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 96, 51, 52, 53, 54),
      4,
      7),
 80: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedMulWitnesses.lean',
      '4785b0551cc698af9eced3af251c13d90f636e0b',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 97, 51, 52, 53, 54),
      4,
      7),
 81: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedPowerPostWitnesses.lean',
      '4e028408026ff6234984e65c9842343454f00cac',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 98, 51, 52, 53, 54),
      4,
      7),
 82: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedPowerPrefixWitnesses.lean',
      '3c913da75ae22d279f28e2de1fdc4734bd84d2f9',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 99, 51, 52, 53, 54),
      4,
      7),
 83: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedPowerWitnesses.lean',
      '6ae0c7e744b3f5f56679cd734b1bb82c497ed485',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 100, 51, 52, 53, 54),
      4,
      7),
 84: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarSignedShiftWitnesses.lean',
      '8250d6bc73abaeb6c5ccd4c21d3a8a9c702ea744',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 101, 51, 52, 53, 54),
      4,
      7),
 85: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarTotality.lean',
      '9a7712286c18b87ed384026ee10da8caf5fe4684',
      55,
      (56, 57, 58, 59, 60, 61),
      5,
      8),
 86: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarTypedWitnesses.lean',
      '0d27e75ee03c77c0ac85169484cc77924dadce81',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 102, 51, 52, 53, 54),
      4,
      7),
 87: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarUnsignedMulWitnesses.lean',
      '6425c68ce9ecddc5992803d682f1703c16b323c5',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 103, 51, 52, 53, 54),
      4,
      7),
 88: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarValuesWitnesses.lean',
      '69498a523cfec7492c0c8147c3a0299697db06fd',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 104, 51, 52, 53, 54),
      4,
      7),
 89: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarWidthGuardsWitnesses.lean',
      '5373a0464c90862bdedd4083cb6b1517d03aacb7',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 105, 51, 52, 53, 54),
      4,
      7),
 90: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarWidthsWitnesses.lean',
      '469966d5795aa11086e298da8e99554abaf051ea',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 106, 51, 52, 53, 54),
      4,
      7),
 91: ('tests/h62/item2/audit-g25-scalar-lowering/ScalarWrappingWitnesses.lean',
      '8acb3d0edb8c3d0417864dcc677e7af54b889874',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 107, 51, 52, 53, 54),
      4,
      7),
 92: ('tests/h62/item2/audit-g25-scalar-lowering/SliceWitnesses.lean',
      '4439e1bdc089b7de3f77e7890b525646ff5f73a7',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 108, 51, 52, 53, 54),
      4,
      7),
 93: ('tests/h62/item2/audit-g25-scalar-lowering/SuccessAxioms.lean',
      'cad77a459de274b69d0ff01dd149dd2051c8b208',
      109,
      (110, 111, 112, 113, 114, 115, 116),
      6,
      9),
 94: ('tests/h62/item2/audit-g25-scalar-lowering/SuccessControls.lean',
      '4243570f89171877631a8373f170cc1ce5d07c67',
      55,
      (56, 57, 58, 59, 60, 61),
      5,
      8),
 95: ('tests/h62/item2/audit-g25-scalar-lowering/WitnessCommand.lean',
      '32f0c36fea99573b2ca0a9607e0dd031be2154f3',
      38,
      (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 117, 51, 52, 53, 54),
      4,
      7),
 126: ('tests/h62/item2/audit-precompiles/BasicWitnesses.lean',
       'b7df9dc49765e113e4a1fdab648136bff3237704',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129),
       7,
       10),
 127: ('tests/h62/item2/audit-precompiles/BlsWitnesses.lean',
       '8203905d08494c87b837e3e3c61f78dd01f5a92e',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 130, 129),
       7,
       10),
 128: ('tests/h62/item2/audit-precompiles/BridgeBytesGasWitnesses.lean',
       'c92d0dbf73b15a07cdcd165446a8bf981c4a1244',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 131, 129),
       7,
       10),
 129: ('tests/h62/item2/audit-precompiles/BridgeFidelity.lean',
       '2edaaef5970f8f8c7173c6b08faaa510656f25e0',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 132, 129),
       7,
       10),
 130: ('tests/h62/item2/audit-precompiles/BridgeHeaderWitnesses.lean',
       'acb504e8ae3a46483e7cecce267739e71846947e',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 133, 129),
       7,
       10),
 131: ('tests/h62/item2/audit-precompiles/BridgeIdentityWitnesses.lean',
       'cf5361d8af9a73804b49cbc70f8c1f04a97830fa',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 134, 129),
       7,
       10),
 134: ('tests/h62/item2/audit-precompiles/CoreWitnesses.lean',
       '407dd29b78db2879f7e6f3b51ecb6dc3c01e02c8',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129),
       7,
       10),
 135: ('tests/h62/item2/audit-precompiles/DataWitnesses.lean',
       'e350e7bb41cb2e33447d43fd46e61153b2b1e53b',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129),
       7,
       10),
 137: ('tests/h62/item2/audit-precompiles/OsakaWitnesses.lean',
       '6d1439b65ac074fc813cac46abdd8d764fdd4388',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 130, 129),
       7,
       10),
 138: ('tests/h62/item2/audit-precompiles/PointEvalSuccess.lean',
       'd00806002a70399a58387e346adf312552dd45fb',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 135, 129),
       7,
       10),
 139: ('tests/h62/item2/audit-precompiles/PointEvalWitnesses.lean',
       '837e50e6f22e2bff7eaf402eab028a214bf2ba03',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 130, 129),
       7,
       10),
 140: ('tests/h62/item2/audit-precompiles/RemainingCoreFidelity.lean',
       'd934555f3f674ac2f6d17fe133303a96daa61175',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 136, 129),
       7,
       10),
 141: ('tests/h62/item2/audit-precompiles/StipendControl.lean',
       'b871f88c80a5dcc5691f72569939ea33329a562b',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 137, 129),
       7,
       10),
 142: ('tests/h62/item2/audit-precompiles/StipendWitnesses.lean',
       '7e454fd36b03b558519911a6927bee402100969f',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 130, 129),
       7,
       10),
 143: ('tests/h62/item2/audit-precompiles/TypeFidelity.lean',
       '89ef78bd33ff66ab4a8ce76f1869d348ffe74d98',
       118,
       (119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129),
       7,
       10),
 166: ('tests/h62/item2/audit-v08-adapters/FailureResourceWitnesses.lean',
       '1a75d3336d17430b031d664ca59549796c4e2f3d',
       138,
       (139, 140, 141, 142, 143, 144, 145, 146),
       8,
       11),
 170: ('tests/h62/item2/audit-v08-adapters/LocalGuardStatementCensus.lean',
       'f27aa4e1b295fe16c5735416d3530aaf5c71cbcc',
       147,
       (148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158),
       9,
       12),
 171: ('tests/h62/item2/audit-v08-adapters/LocalGuardSuccess.lean',
       '95b763afeefe0d237ee71b45aa605703faf98f08',
       147,
       (149, 150, 151, 159, 160, 161, 162),
       10,
       13),
 175: ('tests/h62/item2/audit-v08-adapters/ResourceStatementCensus.lean',
       '41799972093bed91c33a4e88e9c7d2d1a1d4e676',
       138,
       (163, 139, 142, 164, 165, 166, 167, 157, 158, 168),
       11,
       14),
 228: ('tests/h62/item2/audit-v10-storage/ConditionalH24V2Controls.lean',
       '9caa678a37e3984963d2f3492e6cd5ddc30256d1',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 229: ('tests/h62/item2/audit-v10-storage/H19ReachableBalanceControls.lean',
       '541402d2fa94f9b361547abe87d41fc15b30ca2f',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 230: ('tests/h62/item2/audit-v10-storage/H24V2Controls.lean',
       'ff8f0ca18055ea234a9c586ecedd16412d7f0763',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 231: ('tests/h62/item2/audit-v10-storage/SourceAstCompoundTypesControls.lean',
       'b7488f8838ad9f1b2074f78fbe16fe3c173b1191',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 232: ('tests/h62/item2/audit-v10-storage/SourceAstCorrespondenceControls.lean',
       'a65672e57a593acf89177718581709fb6f7060f1',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 233: ('tests/h62/item2/audit-v10-storage/SourceAstExpressionsControls.lean',
       'b34b0f3e6a9a81a933f4c4447c1e64a3076517df',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 234: ('tests/h62/item2/audit-v10-storage/SourceAstStatementsControls.lean',
       'f9f6167ba26f7338889801f2de729c656380d816',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 235: ('tests/h62/item2/audit-v10-storage/SourceAstTypesControls.lean',
       '7157b83c0919170f2c65204319184ea693c32aaf',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 236: ('tests/h62/item2/audit-v10-storage/SourceAstUnitControls.lean',
       '1cd1e2aaadcdce726a3a091b759ac9320f42269f',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 237: ('tests/h62/item2/audit-v10-storage/SourceAstUnitResolutionControls.lean',
       '966e1d5c0def06aa9d7ccb65735736d9f0843290',
       169,
       (170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181),
       12,
       15),
 238: ('tests/h62/item2/audit-yul/AllocationWitnesses.lean',
       'bde895103e47e2da83a0320e44776f089b2b2329',
       182,
       (183, 184, 185, 186, 187, 188, 189),
       13,
       16),
 239: ('tests/h62/item2/audit-yul/DefaultWitnessControls.lean',
       'a5368e151b12b6d2601b126d9d2557d7de277949',
       190,
       (191, 192, 193, 194, 195, 196, 197),
       14,
       17),
 240: ('tests/h62/item2/audit-yul/DefaultWitnesses.lean',
       'e7e1f566d1c9d5d92ad2dd0c6dfd4d884367dfbe',
       190,
       (191, 198, 193, 194, 195, 196, 197),
       14,
       17),
 241: ('tests/h62/item2/audit-yul/ImpossiblePremises.lean',
       '5fe5320c44bf4a852abb76d54eb49cc2701b0804',
       190,
       (191, 199, 193, 194, 195, 196, 197),
       14,
       17),
 244: ('tests/h62/item2/audit-yul/RefutationFidelity.lean',
       '2cd26f1496edc3132ca6c9246127dfb00cf97011',
       190,
       (191, 200, 193, 194, 195, 196, 197),
       14,
       17),
 245: ('tests/h62/item2/audit-yul/Refutations.lean',
       '7b4d8ede8cb825dd88a5065c4de12b590ba7d1ec',
       190,
       (191, 201, 193, 194, 195, 196, 197),
       14,
       17),
 246: ('tests/h62/item2/audit-yul/ReservedRefutation.lean',
       '65d6b22631fcb7ed122578267be4f1fc6decf6b3',
       182,
       (202, 203, 185, 186, 187, 188, 189),
       13,
       16),
 248: ('tests/h62/item2/audit-yul/Success.lean',
       '98940f6102ba6bcd45fa4519015b59d320dd91cd',
       190,
       (191, 204, 193, 194, 195, 196, 197),
       14,
       17),
 269: ('tests/h62/item4/generic-primitive-packets/SubFixtures.lean',
       '33cf1b9a2ebb7dbae42f99a3f5f9c4ba5e1df7cc',
       205,
       (206, 207, 208, 209, 210, 211),
       15,
       18),
 276: ('tests/h62/item4/generic-structuredflow/GenericMapped.lean',
       'd6a8f7697dc57e75c289cacacfc34f37d73db545',
       212,
       (213, 214, 215, 216, 217, 218),
       16,
       19),
 277: ('tests/h62/item4/generic-yul-views/Fixtures.lean',
       '09c071104e27d69e3e7739ac760cf2df186efa00',
       219,
       (220, 221, 222, 223, 224),
       17,
       20),
 291: ('tests/h62/item6/migrate-examples/InterfaceDump.lean',
       '7f0779664ac8924e0696c238ffe3dbb084482880',
       225,
       (226, 227, 228, 229, 230),
       18,
       21),
 292: ('tests/h62/item6/migrate-language/DecideFixture.lean',
       'b7bc3642cabc13b3607576dff3dda4e405361c47',
       231,
       (231, 232, 233, 234, 235, 236),
       19,
       22),
 309: ('tests/h62/item6/migrate-sortcheck/ConstructorTags.lean',
       '85ec7cf7032752c98ec91f87ad328adcb514e8c1',
       237,
       (238, 239, 240, 241, 242, 243),
       20,
       23),
 310: ('tests/h62/item6/migrate-sortcheck/Interfaces.lean',
       'ea71f3dbe7caa9e8262e60bab712b85c6be14624',
       237,
       (238, 239, 244, 245, 246, 247, 248),
       21,
       24),
 311: ('tests/h62/item6/migrate-sortcheck/ParserCases.lean',
       'dec509d8c0bfb54dc63b63c0a2988a6e6545b433',
       249,
       (250, 239, 251),
       22,
       25),
 316: ('tests/h62/item6/migrate-storage/ApiControls.lean',
       '89930fd5dfcce68766b72cf4d956d2807cf2bbed',
       252,
       (253, 254, 255, 256, 257, 258, 259),
       23,
       26),
 317: ('tests/h62/item6/migrate-storage/InterfaceHashes.lean',
       '7c9ab8486c6f731471763b55eb582e131fff58cd',
       252,
       (253, 254, 255, 256, 257, 258, 259),
       23,
       26)}

def _lsdv2_expand(spec):
    path, source_blob, driver_id, binding_ids, operation_id, purpose_id = spec
    frame = lambda i: dict(zip(('path', 'blob', 'line'), H62_LSDV2_FRAMES[i]))
    driver = frame(driver_id)
    return dict(kind=H62_LSDV2_KIND, path=path, source_blob=source_blob,
                input_revision='296a622f08ed0d6dfde8a634993baadc0741a4a1',
                command=['python3', '-B', driver['path']], driver=driver,
                bindings=[frame(i) for i in binding_ids], operation=H62_LSDV2_OPERATIONS[operation_id],
                purpose=H62_LSDV2_PURPOSES[purpose_id])


H62_LSDV2_REVIEWED = {case: _lsdv2_expand(spec) for case, spec in H62_LSDV2_CASES.items()}


def _lsdv2_shared(name): return globals()[name]


def _lsdv2_contract(entry):
    required = {'kind', 'path', 'source_blob', 'input_revision', 'command', 'driver', 'bindings', 'operation', 'purpose'}
    if (not isinstance(entry, dict) or set(entry) != required or entry['kind'] != H62_LSDV2_KIND
            or not all(isinstance(entry[k], str) and entry[k].strip()
                       for k in ('path', 'source_blob', 'input_revision', 'operation', 'purpose'))
            or not isinstance(entry['driver'], dict) or not isinstance(entry['bindings'], list)):
        raise ValueError('invalid H62 source-data v2 contract')
    for key in ('source_blob', 'input_revision'):
        if not _lsdv2_shared('re').fullmatch('[0-9a-f]{40}', entry[key]):
            raise ValueError('invalid H62 source-data v2 pin')
    for frame in [entry['driver']] + entry['bindings']:
        if (not isinstance(frame, dict) or set(frame) != {'path', 'blob', 'line'}
                or not isinstance(frame['path'], str) or not isinstance(frame['blob'], str)
                or not _lsdv2_shared('re').fullmatch('[0-9a-f]{40}', frame['blob'])
                or type(frame['line']) is not int or frame['line'] < 1):
            raise ValueError('invalid H62 source-data v2 frame')
    if entry['command'] != _lsdv2_shared('_h62_data_command')(entry['driver']['path']):
        raise ValueError('unsupported H62 source-data v2 command')


def _lsdv2_root(classifier, graph, catalog, entry):
    _lsdv2_contract(entry)
    p, revision, driver = entry['path'], entry['input_revision'], entry['driver']
    frames = [driver] + entry['bindings']
    pins = [(p, entry['source_blob'])] + [(f['path'], f['blob']) for f in frames]
    repo = graph.repo
    if not _lsdv2_shared('_role_current')(classifier, repo, catalog, entry, pins): return
    if any(repo.tree[q][0] not in ('100644', '100755') for q, _ in pins):
        raise ValueError('unsupported H62 source-data v2 object mode')
    _lsdv2_shared('_check_lines')(repo, frames)
    if any(classifier['excluded'](q) for q, _ in pins): return
    if not _lsdv2_shared('_h62_data_entry_root')(graph, driver['path'], driver['blob']):
        if revision == repo.ref: raise ValueError('H62 source-data v2 lacks kept direct driver')
        return
    if any(root['path'] == p for root in graph.roots.values()): return
    identity = H62_LSDV2_PREFIX + p
    graph.root(p, 'reviewed H62 non-native source-data v2 role',
               _lsdv2_shared('shlex').join(entry['command']), driver['path'], driver['line'], root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update(source_only=True, source_blob=entry['source_blob'],
        program_role=H62_LSDV2_KIND, source_declaration_revision=revision,
        driver=dict(driver), bindings=[dict(f) for f in entry['bindings']],
        operation=entry['operation'], purpose=entry['purpose'],
        validation_at_measured_revision={'status': 'unavailable', 'command': list(entry['command']),
            'reason': 'Reviewed non-native source contract only; no demonstrated invocation. '
                      'No execution, pass, read-anchor, dependency, helper, import, generated-output, proof or runtime credit.'})


def _lsdv2_inputs(classifier, graph, catalog, rows):
    rows = _lsdv2_shared('merge_fragment_entries')(H62_LSDV2_SECTION, [], rows)
    entries = []
    for row in rows:
        if (set(row) != {'version', 'cases'} or type(row['version']) is not int or row['version'] != 2
                or not isinstance(row['cases'], list) or not row['cases']
                or any(type(case) is not int or case < 1 for case in row['cases'])
                or row['cases'] != sorted(set(row['cases']))):
            raise ValueError('invalid H62 source-data v2 selection')
        for case in row['cases']:
            if case not in H62_LSDV2_REVIEWED:
                raise ValueError('unreviewed H62 source-data v2 case')
            entry = H62_LSDV2_REVIEWED[case]
            _lsdv2_contract(entry)
            entries.append(entry)
    if len({entry['path'] for entry in entries}) != len(entries):
        raise ValueError('conflicting H62 source-data v2 targets')
    if any(e['path'] == old.get('path') for e in entries for old in catalog['standalone']):
        raise ValueError('conflicting standalone and H62 source-data v2 definitions')
    local = dict(catalog, standalone=catalog['standalone'] + entries)
    for entry in entries: _lsdv2_root(classifier, graph, local, entry)


def _lsdv2_controls(env):
    """Synthetic actual source reads test opt-in, pins, roots and non-propagation."""
    global H62_LSDV2_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    driver, target, child = 'tests/lsdv2_driver.py', 'tests/lsdv2_input.lean', 'tests/lsdv2_child.lean'
    text = ('from pathlib import Path\n'
            'print(Path("tests/lsdv2_input.lean").read_text())\n')
    repo = commit({driver: text, target: '#eval 1\n', child: '#eval 2\n'}, 'H3099 source-data v2 controls')
    frame = lambda p, n: dict(path=p, blob=blob(repo, p), line=n)
    entry = dict(kind=H62_LSDV2_KIND, path=target, source_blob=blob(repo, target), input_revision=repo.ref,
                 command=['python3', '-B', driver], driver=frame(driver, 2), bindings=[frame(driver, 1)],
                 operation='literal-read-text', purpose='Synthetic literal source read only.')
    source = dict(kind=_lsdv2_shared('SOURCE_ONLY_KIND'), path=driver, input_revision=repo.ref,
                  source_blob=blob(repo, driver), command=['python3', '-B', driver], entry_line=2,
                  purpose='Synthetic direct driver source.')
    route = lambda cases: {H62_LSDV2_SECTION: [dict(version=2, cases=cases)]}
    saved = H62_LSDV2_REVIEWED
    try:
        H62_LSDV2_REVIEWED = {1: entry}
        baseline, base_rows = run(repo, standalone=[source])
        assert base_rows[target]['class'] != 'keep'
        model, rows = run(repo, route([1]), standalone=[source])
        identity = H62_LSDV2_PREFIX + target
        root = model['entry_points'][identity]
        assert rows[target]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert root['program_role'] == H62_LSDV2_KIND and 'derived_from' not in root
        assert {k: v for k, v in model['entry_points'].items() if k != identity} == baseline['entry_points']
        assert all(_lsdv2_shared('canonical')(row) == _lsdv2_shared('canonical')(base_rows[path])
                   for path, row in rows.items() if path != target)
        graph = env['classifier']['Graph'](repo); graph.roots.update(model['entry_points'])
        assert _lsdv2_shared('_anchor_root')(graph, identity, [frame(target, 1)]) == (None, None)
        graph.edge(target, child, 1, 'must not propagate source-only credit')
        assert child not in graph.chains()
        for selection in ([], [True], [0], [-1], [2], [1, 1], ['1'], [2, 1]):
            rejected(repo, 'H62 source-data v2', route(selection), standalone=[source])
        for row in (dict(version=True, cases=[1]), dict(version=1, cases=[1]),
                    dict(version=2, cases=[1], extra=True), dict(version=2, cases='1')):
            rejected(repo, 'H62 source-data v2', {H62_LSDV2_SECTION: [row]}, standalone=[source])
        rejected(repo, 'lacks kept direct driver', route([1]))
        try: _lsdv2_inputs(env['classifier'], None, {'standalone': [dict(entry)]}, route([1])[H62_LSDV2_SECTION])
        except ValueError as error: assert 'conflicting standalone' in str(error)
        else: raise AssertionError('v2 accepted conflicting standalone declaration')
        later = commit({'tests/lsdv2_later.txt': 'later\n'}, 'H3099 later unchanged pins')
        assert run(later, route([1]), standalone=[source])[1][target]['class'] == 'keep'
        assert run(later, route([1]))[1][target]['class'] != 'keep'
        for path, value, original in ((target, '#eval 3\n', '#eval 1\n'),
                                      (driver, text + '# changed\n', text)):
            changed = commit({path: value}, 'H3099 changed pinned input')
            assert run(changed, route([1]), standalone=[source])[1][target]['class'] != 'keep'
            H62_LSDV2_REVIEWED = {1: dict(entry, input_revision=changed.ref)}
            rejected(changed, 'source mismatch', route([1]), standalone=[source])
            H62_LSDV2_REVIEWED = {1: entry}
            commit({path: original}, 'H3099 restore source')
        for change in ({'derived_from': 'other'}, {'python_import_role': True}, {'program_form_role': True},
                       {'source_dependency_role': True}, {'documentation_reference_role': True},
                       {'command': 'python3 ' + driver}, {'source_blob': '0' * 40}):
            graph = env['classifier']['Graph'](repo)
            graph.roots['driver'] = dict(path=driver, command='python3 -B ' + driver,
                                         source_blob=entry['driver']['blob'])
            graph.roots['driver'].update(change)
            try: _lsdv2_inputs(env['classifier'], graph, {'standalone': []}, route([1])[H62_LSDV2_SECTION])
            except ValueError as error: assert 'lacks kept direct driver' in str(error)
            else: raise AssertionError('v2 promoted an indirect or stale driver')
        H62_LSDV2_REVIEWED = {}
        rejected(repo, 'unreviewed H62 source-data v2', route([1]), standalone=[source])
    finally: H62_LSDV2_REVIEWED = saved


_lsdv2_shared('register_consumer_section')(H62_LSDV2_SECTION, ('version',), False, _lsdv2_inputs)
_lsdv2_shared('FORM_CONTROLS').append(_lsdv2_controls)


def _lsdv2_binding_controls(env):
    """An independently pinned selector cannot be changed, excluded or symlinked."""
    global H62_LSDV2_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    driver, target, selector = 'tests/lsdv2_bound.py', 'tests/lsdv2_bound.lean', 'tests/lsdv2_selector.txt'
    text = ('from pathlib import Path\n'
            'name = Path("tests/lsdv2_selector.txt").read_text().strip()\n'
            'print(Path(name).read_text())\n')
    repo = commit({driver: text, target: '#eval 7\n', selector: target + '\n'}, 'H3099 independent selector')
    frame = lambda p, n: dict(path=p, blob=blob(repo, p), line=n)
    entry = dict(kind=H62_LSDV2_KIND, path=target, source_blob=blob(repo, target), input_revision=repo.ref,
                 command=['python3', '-B', driver], driver=frame(driver, 3),
                 bindings=[frame(driver, 2), frame(selector, 1)], operation='fixed-selector-read-text',
                 purpose='Synthetic pinned fixed selector, never arbitrary caller input.')
    source = dict(kind=_lsdv2_shared('SOURCE_ONLY_KIND'), path=driver, input_revision=repo.ref,
                  source_blob=blob(repo, driver), command=['python3', '-B', driver], entry_line=3,
                  purpose='Synthetic selector driver source.')
    route = {H62_LSDV2_SECTION: [dict(version=2, cases=[1])]}
    saved = H62_LSDV2_REVIEWED
    try:
        for contract in saved.values(): _lsdv2_contract(contract)
        H62_LSDV2_REVIEWED = {1: entry}
        assert run(repo, route, standalone=[source])[1][target]['class'] == 'keep'
        H62_LSDV2_REVIEWED = {1: dict(entry, bindings=[frame(driver, 2), frame(selector, 99)])}
        rejected(repo, 'location mismatch', route, standalone=[source])
        H62_LSDV2_REVIEWED = {1: entry}
        changed = commit({selector: 'tests/other.lean\n'}, 'H3099 changed independent selector')
        assert run(changed, route, standalone=[source])[1][target]['class'] != 'keep'
        H62_LSDV2_REVIEWED = {1: dict(entry, input_revision=changed.ref)}
        rejected(changed, 'source mismatch', route, standalone=[source])
        H62_LSDV2_REVIEWED = {1: entry}
        for excluded in (driver, target, selector):
            graph = env['classifier']['Graph'](repo)
            graph.roots['driver'] = dict(path=driver, command='python3 -B ' + driver,
                                         source_only=True, source_blob=entry['driver']['blob'])
            classifier = dict(env['classifier'], excluded=lambda path: path == excluded)
            _lsdv2_inputs(classifier, graph, {'standalone': []}, route[H62_LSDV2_SECTION])
            assert H62_LSDV2_PREFIX + target not in graph.roots
        for path in (driver, target, selector):
            original = repo.tree[path]
            try:
                repo.tree[path] = ('120000',) + original[1:]
                graph = env['classifier']['Graph'](repo)
                try: _lsdv2_inputs(env['classifier'], graph, {'standalone': []}, route[H62_LSDV2_SECTION])
                except ValueError as error: assert 'object mode' in str(error)
                else: raise AssertionError('v2 accepted non-regular provenance object')
            finally: repo.tree[path] = original
    finally: H62_LSDV2_REVIEWED = saved


_lsdv2_shared('FORM_CONTROLS').append(_lsdv2_binding_controls)
