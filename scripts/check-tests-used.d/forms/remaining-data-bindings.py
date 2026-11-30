# H3021: opt-in source retention for individually reviewed data inputs.
# Loaded only through registry.py. Reviewed tuples pin the operation and its
# exact source, driver, and ordered invocation/import/read provenance.
#
# Row: kind, path, source_blob, input_revision (full commit), command (the
# driver's bare python3 -B or bash entry prefix), driver {path, blob, line}, bindings
# (ordered {path, blob, line} invocation/import/read provenance), operation, purpose.
# The reviewed tuple pins every source and provenance location. A kept driver
# entry establishes source identity only; guards, external inputs, environment,
# prerequisites and success are NOT evaluated or certified by this role.
# repo/cwd/default-argument operations are conditional on choosing this checkout
# and the named default; CLI overrides do not establish reads of these bytes.
# Copy/hash/patch operations likewise certify neither execution nor application.
# Changed historical objects are stale; changed current claims are refused.
# No execution, pass, read-anchor, helper, import, output, proof or runtime credit.
# No fragment rows, default roots, exclusions, guards or caps are changed.
H62_REMAINING_DATA_KIND = 'h62-remaining-data-input-role'
H62_REMAINING_DATA_PREFIX = 'h62-remaining-data-input:'
# (target, blob, driver, driver blob, line, ordered provenance frames, operation)
H62_REMAINING_DATA_REVIEWED = frozenset({
    ('tests/h62/item1/duplication-scanner/audit-source.md',
     '29216b0ee3dab497eee49cb71699b1b6ba9387b5',
     'tests/h62/item1/duplication-scanner/test_index.py',
     '4cc6f8a9c905c8ed827805cee1c0baba12e1e268',
     30,
     (('tests/h62/item1/duplication-scanner/test_index.py', '4cc6f8a9c905c8ed827805cee1c0baba12e1e268', 8),
      ('tests/h62/item1/duplication-scanner/test_index.py', '4cc6f8a9c905c8ed827805cee1c0baba12e1e268', 9),
      ('tests/h62/item1/duplication-scanner/test_index.py', '4cc6f8a9c905c8ed827805cee1c0baba12e1e268', 25),
      ('tests/h62/item1/duplication-scanner/test_index.py', '4cc6f8a9c905c8ed827805cee1c0baba12e1e268', 26),
      ('scripts/h62/item1/duplication-scanner/index_audit.py', 'afffc92b649ad5d52b3de263334fb060a2a619d3', 27),
      ('scripts/h62/item1/duplication-scanner/index_audit.py', 'afffc92b649ad5d52b3de263334fb060a2a619d3', 30),
      ('scripts/h62/item1/duplication-scanner/index_audit.py', 'afffc92b649ad5d52b3de263334fb060a2a619d3', 36)),
     'subprocess-audit-argument-read'),
    ('tests/h62/item1/duplication-scanner/header-controls.json',
     '7558edd7d727e810a15560a773c43dd4d0696a18',
     'scripts/h62/item1/duplication-scanner/header_dependencies.py',
     '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
     269,
     (('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       18),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       21),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       26),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       183),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       210),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       264),
      ('scripts/h62/item1/duplication-scanner/bind_signature_fixture.py',
       '7959500d77df619f6db0805b973193d2b473b84b',
       25),
      ('scripts/h62/item1/duplication-scanner/bind_signature_fixture.py',
       '7959500d77df619f6db0805b973193d2b473b84b',
       26)),
     'run-controls-json-read'),
    ('tests/h62/item1/duplication-scanner/header-dependency-pins.json',
     '456f278a15cc350aeb22b3c7a84789ccc75cdb9e',
     'scripts/h62/item1/duplication-scanner/header_dependencies.py',
     '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
     269,
     (('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       18),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       21),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       27),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       203),
      ('scripts/h62/item1/duplication-scanner/header_dependencies.py',
       '9cf6eb556ff236312a45f9d9d3f9ca0995f7fcd5',
       264),
      ('scripts/h62/item1/duplication-scanner/bind_signature_fixture.py',
       '7959500d77df619f6db0805b973193d2b473b84b',
       25),
      ('scripts/h62/item1/duplication-scanner/bind_signature_fixture.py',
       '7959500d77df619f6db0805b973193d2b473b84b',
       26)),
     'run-pins-json-read'),
    ('tests/h62/item1/packet-panic/closure-project-overlay/.gitignore',
     '47e7243480aa13a5a4fa0087b6abef92928e8d3b',
     'scripts/h62/item1/packet-panic/run_overlay_consumer.sh',
     '3966568cfddd69f256e3342db59c29e1c2d12dcb',
     6,
     (('scripts/h62/item1/packet-panic/run_overlay_consumer.sh', '3966568cfddd69f256e3342db59c29e1c2d12dcb', 5),
      ('scripts/h62/item1/packet-panic/run_overlay_consumer.sh', '3966568cfddd69f256e3342db59c29e1c2d12dcb', 8),
      ('scripts/h62/item1/packet-panic/run_overlay_consumer.sh', '3966568cfddd69f256e3342db59c29e1c2d12dcb', 31),
      ('scripts/h62/item1/packet-panic/run_overlay_consumer.sh', '3966568cfddd69f256e3342db59c29e1c2d12dcb', 38),
      ('scripts/h62/item1/packet-panic/run_overlay_consumer.sh', '3966568cfddd69f256e3342db59c29e1c2d12dcb', 47)),
     'conditional-overlay-source-copy'),
    ('tests/h62/item2/audit-abi-world/resume-serial.lakefile.toml',
     'd79cc01a3320ec22d20a56ed15dad22611440cf5',
     'scripts/h62/item2/audit-abi-world/resume_mcp_call.py',
     '68a3a88a246c7da9a75e247c890bedb87206a28e',
     87,
     (('scripts/h62/item2/audit-abi-world/resume_mcp_call.py', '68a3a88a246c7da9a75e247c890bedb87206a28e', 20),
      ('scripts/h62/item2/audit-abi-world/resume_mcp_call.py', '68a3a88a246c7da9a75e247c890bedb87206a28e', 29),
      ('scripts/h62/item2/audit-abi-world/resume_mcp_call.py', '68a3a88a246c7da9a75e247c890bedb87206a28e', 36),
      ('scripts/h62/item2/audit-abi-world/resume_mcp_call.py', '68a3a88a246c7da9a75e247c890bedb87206a28e', 37)),
     'support-source-sha256'),
    ('tests/h62/item2/audit-abi-world/serial.lakefile.toml',
     '36c6b5f8597ee912194fbcd4d7cf260557f35692',
     'scripts/h62/item2/audit-abi-world/mcp_call.py',
     '2ca1426faff254135184084f149b45ddfbd0397a',
     64,
     (('scripts/h62/item2/audit-abi-world/mcp_call.py', '2ca1426faff254135184084f149b45ddfbd0397a', 15),
      ('scripts/h62/item2/audit-abi-world/mcp_call.py', '2ca1426faff254135184084f149b45ddfbd0397a', 24),
      ('scripts/h62/item2/audit-abi-world/mcp_call.py', '2ca1426faff254135184084f149b45ddfbd0397a', 28),
      ('scripts/h62/item2/audit-abi-world/mcp_call.py', '2ca1426faff254135184084f149b45ddfbd0397a', 29)),
     'support-source-sha256'),
    ('tests/h62/item2/audit-compiler-transport/h69-classification.json',
     '984a17c7606ad7759ecf8b8834b870b595cc0892',
     'scripts/h62/item2/audit-compiler-transport/generate_witnesses.py',
     '6e66cbabb951f0fe3ce386e49d424ef96732055f',
     18,
     (('scripts/h62/item2/audit-compiler-transport/generate_witnesses.py',
       '6e66cbabb951f0fe3ce386e49d424ef96732055f',
       17),
      ('scripts/h62/item2/audit-compiler-transport/generate_witnesses.py',
       '6e66cbabb951f0fe3ce386e49d424ef96732055f',
       25)),
     'default-classification-cwd-json-read'),
    ('tests/h62/item2/audit-evm-compiler/coverage.json',
     '5f9ce8d81cb1b7a6f99c7c6a59081a4779366da7',
     'scripts/h62/item2/audit-evm-compiler/manifest_evidence.py',
     '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1',
     7,
     (('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py',
       '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1',
       6),
      ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py',
       '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1',
       11),
      ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py',
       '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1',
       23),
      ('scripts/h62/item2/audit-evm-compiler/manifest_evidence.py',
       '6bb506b8108c5dcaf0739fc776fe9cf5b4fcb8d1',
       26)),
     'source-manifest-sha256'),
    ('tests/h62/item2/audit-evm-compiler/evidence-manifest.json',
     '9347c782c9f5ab09887bf4abcad570f98a2458a3',
     'scripts/h62/item2/audit-evm-compiler/verify_evidence.py',
     'ea344fa9627a75cc632f08caaab49a489362effe',
     75,
     (('scripts/h62/item2/audit-evm-compiler/verify_evidence.py', 'ea344fa9627a75cc632f08caaab49a489362effe', 7),
      ('scripts/h62/item2/audit-evm-compiler/verify_evidence.py', 'ea344fa9627a75cc632f08caaab49a489362effe', 8),
      ('scripts/h62/item2/audit-evm-compiler/verify_evidence.py', 'ea344fa9627a75cc632f08caaab49a489362effe', 72),
      ('scripts/h62/item2/audit-evm-compiler/verify_evidence.py', 'ea344fa9627a75cc632f08caaab49a489362effe', 74),
      ('scripts/h62/item2/audit-evm-compiler/verify_evidence.py',
       'ea344fa9627a75cc632f08caaab49a489362effe',
       24)),
     'default-manifest-json-read'),
    ('tests/h62/item2/audit-exact-verification/witness-ledger.json',
     '7306444a1966ce16d40113915f2776a3ceafb57d',
     'scripts/h62/item2/audit-exact-verification/verify.py',
     'bcb45330c5bddaeac61841f13b9461cccdcfd894',
     13,
     (('scripts/h62/item2/audit-exact-verification/verify.py', 'bcb45330c5bddaeac61841f13b9461cccdcfd894', 15),
      ('scripts/h62/item2/audit-exact-verification/verify.py', 'bcb45330c5bddaeac61841f13b9461cccdcfd894', 18)),
     'cwd-ledger-json-read'),
    ('tests/h62/item2/audit-language/gate-repair-manifest.json',
     '6d09316948fd428e6fd34a58bb8073526ebbc55a',
     'tests/h62/item2/audit-language/test_evidence_relocation.py',
     'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
     210,
     (('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       16),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       79),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       80),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       81),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       90)),
     'fixture-copy-and-json-read'),
    ('tests/h62/item2/audit-language/received-overlays.json',
     '7a356c799eeac6b7fff097532e96507b78330c03',
     'tests/h62/item2/audit-language/test_evidence_relocation.py',
     'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
     210,
     (('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       16),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       79),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       80),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       81),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       82)),
     'fixture-copy-and-json-read'),
    ('tests/h62/item2/audit-language/registration-fragment.md',
     'cc4418df17d2861d219a701d593b958d45e36713',
     'tests/h62/item2/audit-language/test_evidence_relocation.py',
     'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
     210,
     (('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       16),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       195)),
     'registration-text-table-read'),
    ('tests/h62/item2/audit-language/witness-index.json',
     '146fd76a14c0ce06619b246e917cddc6278dbcd0',
     'tests/h62/item2/audit-language/test_evidence_relocation.py',
     'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
     210,
     (('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       16),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       79),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       80),
      ('tests/h62/item2/audit-language/test_evidence_relocation.py',
       'e072aae9ca3d1c8c74a1834f3c3c53b314c0d862',
       81)),
     'fixture-copy-read'),
    ('tests/h62/item2/audit-precompiles/hypothesis-roles.json',
     '61c88889c6f85b26319a480505b8d8cd02a205d5',
     'scripts/h62/item2/audit-precompiles/inventory.py',
     '5084fb4dd02974962044179803d6a81b491323a5',
     268,
     (('scripts/h62/item2/audit-precompiles/inventory.py', '5084fb4dd02974962044179803d6a81b491323a5', 9),
      ('scripts/h62/item2/audit-precompiles/inventory.py', '5084fb4dd02974962044179803d6a81b491323a5', 10),
      ('scripts/h62/item2/audit-precompiles/inventory.py', '5084fb4dd02974962044179803d6a81b491323a5', 175),
      ('scripts/h62/item2/audit-precompiles/census.py', 'f85a629ef472f0557fd1231a3f0b9aafe0a29de6', 16)),
     'hypothesis-roles-json-read'),
    ('tests/h62/item2/audit-readonly-calls/coverage.json',
     '481d3becb456a6c7cbc57be431646e140dceb097',
     'scripts/h62/item2/audit-readonly-calls/loaded_original_types.py',
     '9b7c9d4f5b4a22c3cacf605f464a6ff0407a7c24',
     150,
     (('scripts/h62/item2/audit-readonly-calls/loaded_original_types.py',
       '9b7c9d4f5b4a22c3cacf605f464a6ff0407a7c24',
       18),
      ('scripts/h62/item2/audit-readonly-calls/loaded_original_types.py',
       '9b7c9d4f5b4a22c3cacf605f464a6ff0407a7c24',
       22),
      ('scripts/h62/item2/audit-readonly-calls/loaded_original_types.py',
       '9b7c9d4f5b4a22c3cacf605f464a6ff0407a7c24',
       104)),
     'coverage-source-sha256'),
    ('tests/h62/item2/audit-readonly-calls/semantic-policy.json',
     '3267664c782c2e7eaca676300013e731db50323c',
     'scripts/h62/item2/audit-readonly-calls/test_semantic_census.py',
     '0f17b171d978242a1e6db6447d3b1025e636d0e9',
     77,
     (('scripts/h62/item2/audit-readonly-calls/test_semantic_census.py',
       '0f17b171d978242a1e6db6447d3b1025e636d0e9',
       14),
      ('scripts/h62/item2/audit-readonly-calls/test_semantic_census.py',
       '0f17b171d978242a1e6db6447d3b1025e636d0e9',
       23)),
     'semantic-policy-json-read'),
    ('tests/h62/item2/audit-roadmap/alias-semantic-rules.json',
     '661520b5d66e5921c58dbbcaf781c015cca1448f',
     'scripts/h62/item2/audit-roadmap/semantic_census.py',
     '082609eb0c72e5d77558070749edc588ad072eef',
     185,
     (('scripts/h62/item2/audit-roadmap/semantic_census.py', '082609eb0c72e5d77558070749edc588ad072eef', 15),
      ('scripts/h62/item2/audit-roadmap/semantic_census.py', '082609eb0c72e5d77558070749edc588ad072eef', 16),
      ('scripts/h62/item2/audit-roadmap/semantic_census.py', '082609eb0c72e5d77558070749edc588ad072eef', 112),
      ('scripts/h62/item2/audit-roadmap/semantic_census.py', '082609eb0c72e5d77558070749edc588ad072eef', 114)),
     'alias-rules-json-read'),
    ('tests/h62/item2/audit-roadmap/h69-classification.json',
     '75ba08be514ee135a361df4267292d867519bc5e',
     'scripts/h62/item2/audit-roadmap/audit_report.py',
     'dd1188e4fb7cecfaf9c78a37a38986160602ee50',
     135,
     (('scripts/h62/item2/audit-roadmap/audit_report.py', 'dd1188e4fb7cecfaf9c78a37a38986160602ee50', 15),
      ('scripts/h62/item2/audit-roadmap/audit_report.py', 'dd1188e4fb7cecfaf9c78a37a38986160602ee50', 16),
      ('scripts/h62/item2/audit-roadmap/audit_report.py', 'dd1188e4fb7cecfaf9c78a37a38986160602ee50', 52)),
     'classification-json-read'),
    ('tests/h62/item2/audit-roadmap/result-family-rules.json',
     '9d04dcbc1f79a5c5ad2136ead19eb5e15116ed0b',
     'scripts/h62/item2/audit-roadmap/semantic_census.py',
     '082609eb0c72e5d77558070749edc588ad072eef',
     185,
     (('scripts/h62/item2/audit-roadmap/semantic_census.py', '082609eb0c72e5d77558070749edc588ad072eef', 15),
      ('scripts/h62/item2/audit-roadmap/semantic_census.py', '082609eb0c72e5d77558070749edc588ad072eef', 16),
      ('scripts/h62/item2/audit-roadmap/semantic_census.py', '082609eb0c72e5d77558070749edc588ad072eef', 111),
      ('scripts/h62/item2/audit-roadmap/semantic_census.py', '082609eb0c72e5d77558070749edc588ad072eef', 113)),
     'result-rules-json-read'),
    ('tests/h62/item2/audit-roadmap/source-classification-rules.json',
     'abee05d5727954840abdfe40793a886bb8408129',
     'scripts/h62/item2/audit-roadmap/source_census.py',
     '1b76c3702ba129ecf6bf30c68337a93f06b6a71e',
     438,
     (('scripts/h62/item2/audit-roadmap/source_census.py', '1b76c3702ba129ecf6bf30c68337a93f06b6a71e', 18),
      ('scripts/h62/item2/audit-roadmap/source_census.py', '1b76c3702ba129ecf6bf30c68337a93f06b6a71e', 19),
      ('scripts/h62/item2/audit-roadmap/source_census.py', '1b76c3702ba129ecf6bf30c68337a93f06b6a71e', 303)),
     'source-rules-json-read'),
    ('tests/h62/item2/audit-roadmap/witness-index.json',
     '149689d315eb7f7ab3c05e17b721f978f3ce2815',
     'scripts/h62/item2/audit-roadmap/audit_report.py',
     'dd1188e4fb7cecfaf9c78a37a38986160602ee50',
     135,
     (('scripts/h62/item2/audit-roadmap/audit_report.py', 'dd1188e4fb7cecfaf9c78a37a38986160602ee50', 15),
      ('scripts/h62/item2/audit-roadmap/audit_report.py', 'dd1188e4fb7cecfaf9c78a37a38986160602ee50', 16),
      ('scripts/h62/item2/audit-roadmap/audit_report.py', 'dd1188e4fb7cecfaf9c78a37a38986160602ee50', 80)),
     'witness-index-json-read'),
    ('tests/h62/item2/audit-v07-lowering/frozen-reproduction.json',
     '547ebd3592756eec4d56f2a557ef4bb6063ae7a0',
     'scripts/h62/item2/audit-v07-lowering/compare_source_drift.py',
     '2d7a385d38010ee51093f8f973a8c3f5ae6375eb',
     77,
     (('scripts/h62/item2/audit-v07-lowering/compare_source_drift.py',
       '2d7a385d38010ee51093f8f973a8c3f5ae6375eb',
       73),
      ('scripts/h62/item2/audit-v07-lowering/compare_source_drift.py',
       '2d7a385d38010ee51093f8f973a8c3f5ae6375eb',
       74),
      ('scripts/h62/item2/audit-v07-lowering/compare_source_drift.py',
       '2d7a385d38010ee51093f8f973a8c3f5ae6375eb',
       25)),
     'repo-argument-frozen-json-read'),
    ('tests/h62/item2/audit-v08-adapters/local-guard-ledger.json',
     '34e5b1ccef4f79ac50c45cc0b73121e6a5f83a17',
     'scripts/h62/item2/audit-v08-adapters/accept_local_guard.py',
     '7de014d46dbeae200c3b5af3576889c662457e19',
     52,
     (('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py',
       '7de014d46dbeae200c3b5af3576889c662457e19',
       7),
      ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py',
       '7de014d46dbeae200c3b5af3576889c662457e19',
       11),
      ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py',
       '7de014d46dbeae200c3b5af3576889c662457e19',
       12),
      ('scripts/h62/item2/audit-v08-adapters/accept_local_guard.py',
       '7de014d46dbeae200c3b5af3576889c662457e19',
       14),
      ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py',
       'd77e06ae0548ee86b3320f816a87d34706992965',
       8)),
     'repo-argument-local-guard-json-read'),
    ('tests/h62/item2/audit-v08-adapters/witness-ledger.json',
     '3f7d4ace31ef35d8b29f544445b28708d4a773d0',
     'scripts/h62/item2/audit-v08-adapters/accept_witnesses.py',
     'd77e06ae0548ee86b3320f816a87d34706992965',
     77,
     (('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py',
       'd77e06ae0548ee86b3320f816a87d34706992965',
       26),
      ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py',
       'd77e06ae0548ee86b3320f816a87d34706992965',
       27),
      ('scripts/h62/item2/audit-v08-adapters/accept_witnesses.py',
       'd77e06ae0548ee86b3320f816a87d34706992965',
       29)),
     'repo-argument-witness-ledger-json-read'),
    ('tests/h62/item2/audit-v09-passes/selected-heap-artifacts.json',
     '70c09b0d65eb423a4c4de0ff0f956943f9feb2b7',
     'scripts/h62/item2/audit-v09-passes/selected_heap_artifacts.py',
     'a28eff78b56fb96e373ab7e0254484a50c61260a',
     74,
     (('scripts/h62/item2/audit-v09-passes/selected_heap_artifacts.py',
       'a28eff78b56fb96e373ab7e0254484a50c61260a',
       15),
      ('scripts/h62/item2/audit-v09-passes/selected_heap_artifacts.py',
       'a28eff78b56fb96e373ab7e0254484a50c61260a',
       16),
      ('scripts/h62/item2/audit-v09-passes/selected_heap_artifacts.py',
       'a28eff78b56fb96e373ab7e0254484a50c61260a',
       64),
      ('scripts/h62/item2/audit-v09-passes/selected_heap_artifacts.py',
       'a28eff78b56fb96e373ab7e0254484a50c61260a',
       34)),
     'selected-artifact-json-read'),
    ('tests/h62/item2/audit-v10-storage/candidate-bundles.json',
     '6ac7a53b2896e082d1cb4445c2bd7c6220ebf37b',
     'scripts/h62/item2/audit-v10-storage/classify_candidates.py',
     '2b2615aa29b5a4406f3246645b23bb33b0b6e397',
     58,
     (('scripts/h62/item2/audit-v10-storage/classify_candidates.py',
       '2b2615aa29b5a4406f3246645b23bb33b0b6e397',
       17),
      ('scripts/h62/item2/audit-v10-storage/classify_candidates.py',
       '2b2615aa29b5a4406f3246645b23bb33b0b6e397',
       20)),
     'candidate-metadata-json-read'),
    ('tests/h62/item2/audit-yul/witnesses.json',
     '7ff9d813c16399db12409fa0066e9802e2046e78',
     'scripts/h62/item2/audit-yul/record_h69.py',
     '2bc14361c3a88cef809e2ae00a03282984aa8582',
     6,
     (('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 7),
      ('scripts/h62/item2/audit-yul/record_h69.py', '2bc14361c3a88cef809e2ae00a03282984aa8582', 28)),
     'witness-json-read-before-rewrite'),
    ('tests/h62/item3/g52-differential/package.json',
     '2331d59b4f1c9c0699a7695bbcfd051463ec0596',
     'scripts/h62/item3/g52-differential/bootstrap.py',
     '51194a0c5b64b5c260a17bc1645db40cb732a5f5',
     13,
     (('scripts/h62/item3/g52-differential/bootstrap.py', '51194a0c5b64b5c260a17bc1645db40cb732a5f5', 14),
      ('scripts/h62/item3/g52-differential/bootstrap.py', '51194a0c5b64b5c260a17bc1645db40cb732a5f5', 38),
      ('scripts/h62/item3/g52-differential/bootstrap.py', '51194a0c5b64b5c260a17bc1645db40cb732a5f5', 39)),
     'reference-package-source-copy'),
    ('tests/h62/item4/generic-p10/owner-migration.patch',
     '298a87f92a7b62ac2522890910f5280649dfa072',
     'scripts/h62/item4/generic-p10/accept_semantics.py',
     'f08074788981d2635375dcd531c34621ab29faa8',
     89,
     (('scripts/h62/item4/generic-p10/accept_semantics.py', 'f08074788981d2635375dcd531c34621ab29faa8', 38),
      ('scripts/h62/item4/generic-p10/accept_semantics.py', 'f08074788981d2635375dcd531c34621ab29faa8', 41),
      ('scripts/h62/item4/generic-p10/accept_semantics.py', 'f08074788981d2635375dcd531c34621ab29faa8', 45),
      ('scripts/h62/item4/generic-p10/accept_semantics.py', 'f08074788981d2635375dcd531c34621ab29faa8', 82),
      ('scripts/h62/item4/generic-p10/accept_semantics.py', 'f08074788981d2635375dcd531c34621ab29faa8', 49)),
     'owner-patch-apply-check-input'),
    ('tests/h62/item5/statement-graph/catalog.json',
     '0ec5ad0b1cd83455e05aaf6933e5c1b819ff80fb',
     'scripts/h62/item5/statement-graph/verify.py',
     '5568f8e28a28f5daf777efa0c5c7976f2b413a54',
     251,
     (('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 18),
      ('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 20),
      ('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 96),
      ('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 205),
      ('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 206),
      ('scripts/h62/item5/statement-graph/graph.py', '5a455596d3fa56f6e2f82863aab75ed27fa7cba2', 335),
      ('scripts/h62/item5/statement-graph/graph.py', '5a455596d3fa56f6e2f82863aab75ed27fa7cba2', 315),
      ('scripts/h62/item5/statement-graph/graph.py', '5a455596d3fa56f6e2f82863aab75ed27fa7cba2', 326),
      ('scripts/h62/item5/statement-graph/graph.py', '5a455596d3fa56f6e2f82863aab75ed27fa7cba2', 28)),
     'fixture-graph-catalog-argument-read'),
    ('tests/h62/item5/statement-graph/witness-catalog.json',
     'c658b36363aa8dd49dfcc271f9e5d807e794cae3',
     'scripts/h62/item5/statement-graph/verify.py',
     '5568f8e28a28f5daf777efa0c5c7976f2b413a54',
     251,
     (('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 18),
      ('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 20),
      ('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 96),
      ('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 216),
      ('scripts/h62/item5/statement-graph/verify.py', '5568f8e28a28f5daf777efa0c5c7976f2b413a54', 217),
      ('scripts/h62/item5/statement-graph/graph.py', '5a455596d3fa56f6e2f82863aab75ed27fa7cba2', 335),
      ('scripts/h62/item5/statement-graph/graph.py', '5a455596d3fa56f6e2f82863aab75ed27fa7cba2', 315),
      ('scripts/h62/item5/statement-graph/graph.py', '5a455596d3fa56f6e2f82863aab75ed27fa7cba2', 326),
      ('scripts/h62/item5/statement-graph/graph.py', '5a455596d3fa56f6e2f82863aab75ed27fa7cba2', 28)),
     'witness-graph-catalog-argument-read'),
    ('tests/h62/item6/migrate-backend/ApiInventory.lean.in',
     '8d397c6b283cec978fd7ddf8b972e40b0bddcd9a',
     'scripts/h62/item6/migrate-backend/api_inventory.py',
     '5b58267d3510189331ebb81813b2ea63aab2c225',
     212,
     (('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 8),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 9),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 199),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 215),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 218),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 219)),
     'prepare-template-read'),
    ('tests/h62/item6/migrate-backend/ApiInventory.lean.in',
     '8d397c6b283cec978fd7ddf8b972e40b0bddcd9a',
     'scripts/h62/item6/migrate-backend/api_inventory.py',
     '5b58267d3510189331ebb81813b2ea63aab2c225',
     212,
     (('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 8),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 9),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 202),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 224),
      ('scripts/h62/item6/migrate-backend/api_inventory.py', '5b58267d3510189331ebb81813b2ea63aab2c225', 225)),
     'prepare-controls-template-read'),
    ('tests/h62/item6/migrate-hash/coordination.json',
     '27d2219190dd0eb90508de6f954e634fe9fa1bef',
     'scripts/h62/item6/migrate-hash/export.py',
     '6d36c87eb67a627cc2f18185a8ccf42ebba8a3c8',
     4,
     (('scripts/h62/item6/migrate-hash/export.py', '6d36c87eb67a627cc2f18185a8ccf42ebba8a3c8', 4),
      ('scripts/h62/item6/migrate-hash/export.py', '6d36c87eb67a627cc2f18185a8ccf42ebba8a3c8', 36)),
     'coordination-json-read'),
    ('tests/h62/item6/migrate-optimizer/dependency-report.json',
     '0ae74707642aeddc34b404983496eb0c61f02374',
     'scripts/h62/item6/migrate-optimizer/check_split.py',
     '13ec6719953f8f5747dfb6102c5491bb6d8f4235',
     8,
     (('scripts/h62/item6/migrate-optimizer/check_split.py', '13ec6719953f8f5747dfb6102c5491bb6d8f4235', 6),
      ('scripts/h62/item6/migrate-optimizer/check_split.py', '13ec6719953f8f5747dfb6102c5491bb6d8f4235', 9),
      ('scripts/h62/item6/migrate-optimizer/check_split.py', '13ec6719953f8f5747dfb6102c5491bb6d8f4235', 66),
      ('scripts/h62/item6/migrate-optimizer/bulk.py', 'ce94d89ab5ccd7a137b798bb8f151d5ca5034f22', 5)),
     'dependency-report-json-read'),
    ('tests/h62/item6/migrate-root-gate/cache-fixture/lakefile.toml',
     '05416cd5863e03605414478a0fc3eb7c7da0e0bf',
     'scripts/h62/item6/migrate-root-gate/cache-roundtrip.py',
     'ff642bece78b93da3e6cd534cdb66de4e73506b0',
     215,
     (('scripts/h62/item6/migrate-root-gate/cache-roundtrip.py', 'ff642bece78b93da3e6cd534cdb66de4e73506b0', 22),
      ('scripts/h62/item6/migrate-root-gate/cache-roundtrip.py', 'ff642bece78b93da3e6cd534cdb66de4e73506b0', 23),
      ('scripts/h62/item6/migrate-root-gate/cache-roundtrip.py', 'ff642bece78b93da3e6cd534cdb66de4e73506b0', 42)),
     'fixture-member-copytree'),
    ('tests/h62/item6/migrate-storage/collision-bound-owner.patch',
     '3435ad4d465c3b521cbd0646d6f112cf75ea7ecd',
     'scripts/h62/item6/migrate-storage/prepare_owner_overlay.py',
     '15d3c97cded1c7dc804ff8503d9e83e95d263069',
     37,
     (('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py',
       '15d3c97cded1c7dc804ff8503d9e83e95d263069',
       4),
      ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py',
       '15d3c97cded1c7dc804ff8503d9e83e95d263069',
       16),
      ('scripts/h62/item6/migrate-storage/prepare_owner_overlay.py',
       '15d3c97cded1c7dc804ff8503d9e83e95d263069',
       17),
      ('scripts/h62/item6/migrate-storage/census.py', '59a40b765bb4ac3b6ff55ba6c03091889f209700', 7)),
     'owner-patch-digest-read'),
    ('tests/h62/item6/migrate-storage/hashed-layout-proposal.patch',
     '348b4ae881076ca6aaff663e7c4072593f85ea22',
     'scripts/h62/item6/migrate-storage/report.py',
     '70f2ca8194120c34885ba740c10b2e3209b7c8f9',
     5,
     (('scripts/h62/item6/migrate-storage/report.py', '70f2ca8194120c34885ba740c10b2e3209b7c8f9', 4),
      ('scripts/h62/item6/migrate-storage/report.py', '70f2ca8194120c34885ba740c10b2e3209b7c8f9', 10),
      ('scripts/h62/item6/migrate-storage/report.py', '70f2ca8194120c34885ba740c10b2e3209b7c8f9', 28),
      ('scripts/h62/item6/migrate-storage/report.py', '70f2ca8194120c34885ba740c10b2e3209b7c8f9', 38),
      ('scripts/h62/item6/migrate-storage/report.py', '70f2ca8194120c34885ba740c10b2e3209b7c8f9', 39),
      ('scripts/h62/item6/migrate-storage/census.py', '59a40b765bb4ac3b6ff55ba6c03091889f209700', 7)),
     'conditional-h70-proposal-digest-read'),
    ('tests/h62/item6/migrate-testsuite/evidence-manifest.json',
     'dab3d526102d34cd2bbaac18d1b31d976ff9681f',
     'scripts/h62/item6/migrate-testsuite/verify-evidence.py',
     '3a9b31889611c69fd855fc5cc81fa09baf66b229',
     98,
     (('scripts/h62/item6/migrate-testsuite/verify-evidence.py', '3a9b31889611c69fd855fc5cc81fa09baf66b229', 98),
      ('scripts/h62/item6/migrate-testsuite/verify-evidence.py', '3a9b31889611c69fd855fc5cc81fa09baf66b229', 99),
      ('scripts/h62/item6/migrate-testsuite/verify-evidence.py',
       '3a9b31889611c69fd855fc5cc81fa09baf66b229',
       100)),
     'default-manifest-json-read'),
})


def _h62_data_shared(name): return globals()[name]


def _h62_data_key(entry):
    driver = entry['driver']
    return (entry['path'], entry['source_blob'], driver['path'], driver['blob'], driver['line'],
            tuple((f['path'], f['blob'], f['line']) for f in entry['bindings']), entry['operation'])



def _h62_data_command(path):
    return ['bash', path] if path.endswith('.sh') else ['python3', '-B', path]


def _h62_data_entry_root(graph, path, blob):
    command = _h62_data_shared('shlex').join(_h62_data_command(path))
    return any(r['path'] == path and r['command'] == command and 'derived_from' not in r
               and r.get('source_blob', blob) == blob
               and not any(r.get(k) for k in ('python_import_role', 'program_form_role',
                                            'source_dependency_role', 'documentation_reference_role'))
               for r in graph.roots.values())


def h62_remaining_data_root(classifier, graph, catalog, entry):
    """Retain only an exact reviewed source/provenance tuple, without a run."""
    required = {'kind', 'path', 'source_blob', 'input_revision', 'command', 'driver', 'bindings', 'operation', 'purpose'}
    if (set(entry) != required or entry['kind'] != H62_REMAINING_DATA_KIND
            or not all(isinstance(entry[k], str) for k in ('path', 'source_blob', 'operation', 'purpose'))
            or not entry['operation'].strip() or not entry['purpose'].strip()
            or not isinstance(entry['driver'], dict) or not isinstance(entry['bindings'], list)):
        raise ValueError('invalid H62 remaining data input role')
    frames = [entry['driver']] + entry['bindings']
    if any(not isinstance(f, dict) or set(f) != {'path', 'blob', 'line'}
           or not all(isinstance(f[k], str) for k in ('path', 'blob'))
           or not classifier['hex_pin'](f['blob'], 40)
           or type(f['line']) is not int or f['line'] < 1 for f in frames):
        raise ValueError('invalid H62 remaining data provenance')
    p, revision, driver = entry['path'], entry['input_revision'], entry['driver']
    if not isinstance(revision, str) or not classifier['hex_pin'](revision, 40):
        raise ValueError('H62 remaining data requires a full commit revision')
    if entry['command'] != _h62_data_command(driver['path']):
        raise ValueError('unsupported H62 remaining data entry prefix')
    if _h62_data_key(entry) not in H62_REMAINING_DATA_REVIEWED:
        raise ValueError('unreviewed H62 remaining data input: ' + p)
    if any(e is not entry and e.get('path') == p and e.get('input_revision') == revision
           for e in catalog['standalone']):
        raise ValueError('conflicting standalone definitions: ' + p)
    pins = [(p, entry['source_blob'])] + [(f['path'], f['blob']) for f in frames]
    repo = graph.repo
    if not _h62_data_shared('_role_current')(classifier, repo, catalog, entry, pins): return
    if any(repo.tree[q][0] not in ('100644', '100755') for q, _ in pins):
        raise ValueError('unsupported H62 remaining data object mode')
    _h62_data_shared('_check_lines')(repo, frames)
    if any(classifier['excluded'](q) for q, _ in pins): return
    if not _h62_data_entry_root(graph, driver['path'], driver['blob']):
        if revision == repo.ref: raise ValueError('H62 remaining data lacks kept driver source')
        return
    if any(root['path'] == p for root in graph.roots.values()): return
    identity = H62_REMAINING_DATA_PREFIX + p
    graph.root(p, 'reviewed H62 remaining data input source role',
               _h62_data_shared('shlex').join(entry['command']), driver['path'], driver['line'], root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update(source_only=True, source_blob=entry['source_blob'],
        program_role=H62_REMAINING_DATA_KIND, source_declaration_revision=revision,
        driver=dict(driver), bindings=[dict(f) for f in entry['bindings']], operation=entry['operation'], purpose=entry['purpose'],
        validation_at_measured_revision={'status': 'unavailable', 'command': entry['command'],
            'reason': 'Exact source and invocation/import provenance only; no demonstrated invocation. '
                      'No execution, pass, read-anchor, helper, import, output, proof or runtime credit.'})


def h62_remaining_data_controls(env):
    """Synthetic role controls; never populate or infer production bindings."""
    global H62_REMAINING_DATA_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    driver, target, helper = 'tests/remaining_data_control.py', 'tests/remaining_data_control.json', 'tests/remaining_data_helper.py'
    text, lean = 'print("source only")\n', '#eval 1\n'
    repo = commit({driver: text, target: lean, helper: lean}, 'H62 remaining data controls')
    frame = lambda p: {'path': p, 'blob': blob(repo, p), 'line': 1}
    role = {'kind': H62_REMAINING_DATA_KIND, 'path': target, 'source_blob': blob(repo, target),
            'input_revision': repo.ref, 'command': ['python3', '-B', driver],
            'driver': frame(driver), 'bindings': [frame(helper)], 'operation': 'read-json', 'purpose': 'Synthetic source retention.'}
    source = {'kind': _h62_data_shared('SOURCE_ONLY_KIND'), 'path': driver, 'input_revision': repo.ref,
              'source_blob': blob(repo, driver), 'command': ['python3', '-B', driver], 'entry_line': 1,
              'purpose': 'Synthetic driver source.'}
    # Every production tuple refuses a changed target, operation, or provenance.
    classifier = env['classifier']
    for target_path, target_blob, reader, reader_blob, line, bindings, operation in H62_REMAINING_DATA_REVIEWED:
        claim = dict(kind=H62_REMAINING_DATA_KIND, path=target_path, source_blob=target_blob,
                     input_revision='a' * 40, command=_h62_data_command(reader),
                     driver=dict(path=reader, blob=reader_blob, line=line),
                     bindings=[dict(path=p, blob=b, line=n) for p, b, n in bindings],
                     operation=operation, purpose='Production tuple negative control.')
        changes = [dict(source_blob='0' * 40), dict(operation=operation + '-unreviewed'),
                   dict(driver=dict(claim['driver'], line=line + 1)), dict(bindings=[]),
                   dict(bindings=claim['bindings'] + claim['bindings'][:1])]
        if len(bindings) > 1:
            changes.append(dict(bindings=list(reversed(claim['bindings']))))
        for change in changes:
            try: h62_remaining_data_root(classifier, None, {'standalone': []}, dict(claim, **change))
            except ValueError as error: assert 'unreviewed H62' in str(error)
            else: raise AssertionError('changed production binding admitted')
    saved = H62_REMAINING_DATA_REVIEWED
    try:
        H62_REMAINING_DATA_REVIEWED = frozenset({_h62_data_key(role)})
        base_model, base = run(repo, standalone=[source])
        model, rows = run(repo, standalone=[source, role])
        identity = H62_REMAINING_DATA_PREFIX + target
        root = model['entry_points'][identity]
        assert rows[target]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert 'derived_from' not in root and root['program_role'] == H62_REMAINING_DATA_KIND
        assert {k: v for k, v in model['entry_points'].items() if k != identity} == base_model['entry_points']
        assert all(_h62_data_shared('canonical')(r) == _h62_data_shared('canonical')(base[q])
                   for q, r in rows.items() if q != target)
        graph = type('H62DataControlGraph', (), {'roots': model['entry_points']})()
        assert _h62_data_shared('_anchor_root')(graph, identity, [frame(target)]) == (None, None)
        for change, message in (({'extra': True}, 'invalid H62'), ({'purpose': ' '}, 'invalid H62'),
                ({'command': ['python3', driver]}, 'unsupported H62'),
                ({'path': helper}, 'unreviewed H62'), ({'source_blob': '0' * 40}, 'unreviewed H62'),
                ({'input_revision': 'HEAD'}, 'full commit revision'),
                ({'driver': dict(role['driver'], line=True)}, 'invalid H62'),
                ({'driver': dict(role['driver'], line=2)}, 'unreviewed H62'),
                ({'driver': dict(role['driver'], blob='0' * 40)}, 'unreviewed H62'),
                ({'bindings': []}, 'unreviewed H62'),
                ({'operation': 'write-json'}, 'unreviewed H62'),
                ({'operation': ''}, 'invalid H62'),
                ({'bindings': [dict(frame(helper), line=2)]}, 'unreviewed H62'),
                ({'bindings': [dict(frame(helper), extra=True)]}, 'invalid H62')):
            rejected(repo, message, standalone=[source, dict(role, **change)])
        # Exclusions and object modes apply to every pinned participant,
        # even when its blob and the complete reviewed tuple still match.
        for pinned in (target, driver, helper):
            graph = classifier['Graph'](repo)
            graph.roots.update(base_model['entry_points'])
            excluded_classifier = dict(classifier, excluded=lambda p: p == pinned)
            h62_remaining_data_root(excluded_classifier, graph, {'standalone': [role]}, role)
            assert identity not in graph.roots
            original = repo.tree[pinned]
            try:
                repo.tree[pinned] = ('120000',) + original[1:]
                try: h62_remaining_data_root(classifier, graph, {'standalone': [role]}, role)
                except ValueError as error: assert 'unsupported H62 remaining data object mode' in str(error)
                else: raise AssertionError('non-regular pinned participant admitted')
            finally:
                repo.tree[pinned] = original
        rejected(repo, 'conflicting standalone', standalone=[source, role, dict(role, purpose='Other')])
        rejected(repo, 'lacks kept driver source', standalone=[role])
        later = commit({'tests/remaining_data_later.txt': 'later\n'}, 'H62 data later')
        assert run(later, standalone=[role])[1][target]['class'] != 'keep'
        assert run(later, standalone=[source, role])[1][target]['class'] == 'keep'
        for path, value, original in ((target, '#eval 2\n', lean),
                                      (driver, text + '# changed\n', text), (helper, '#eval 2\n', lean)):
            changed = commit({path: value}, 'H62 data changed binding')
            assert run(changed, standalone=[source, role])[1][target]['class'] != 'keep'
            rejected(changed, 'source mismatch', standalone=[dict(role, input_revision=changed.ref)])
            commit({path: original}, 'H62 data restored binding')
        H62_REMAINING_DATA_REVIEWED = frozenset()
        rejected(repo, 'unreviewed H62', standalone=[source, role])
        # Bash copy bindings use the same source-only root gate; neither a
        # dependency nor a derived root can stand in for the reviewed driver.
        shell = 'tests/remaining_data_copy.sh'
        shell_repo = commit({shell: 'cp tests/remaining_data_control.json /external/output\n'}, 'H62 data shell')
        shell_role = dict(role, input_revision=shell_repo.ref, command=['bash', shell],
                          driver=dict(path=shell, blob=blob(shell_repo, shell), line=1))
        H62_REMAINING_DATA_REVIEWED = frozenset({_h62_data_key(shell_role)})
        shell_graph = classifier['Graph'](shell_repo)
        shell_graph.root(shell, 'synthetic shell source', 'bash ' + shell, shell, 1)
        shell_graph.roots[shell].update(source_only=True, source_blob=blob(shell_repo, shell))
        h62_remaining_data_root(classifier, shell_graph, {'standalone': [shell_role]}, shell_role)
        assert shell_graph.roots[identity]['source_only'] and shell_graph.roots[identity]['operation'] == role['operation']
        shell_graph.edge(target, helper, 1, 'must not acquire dependency credit')
        assert helper not in shell_graph.chains()
        shell_graph.roots.pop(identity)
        for change in ({'command': 'sh ' + shell}, {'source_blob': '0' * 40}, {'derived_from': 'x'},
                       {'python_import_role': True}, {'program_form_role': True},
                       {'source_dependency_role': True}, {'documentation_reference_role': True}):
            original = dict(shell_graph.roots[shell])
            shell_graph.roots[shell].update(change)
            assert not _h62_data_entry_root(shell_graph, shell, blob(shell_repo, shell))
            shell_graph.roots[shell] = original
    finally: H62_REMAINING_DATA_REVIEWED = saved
    if not saved:
        rejected(repo, 'unreviewed H62', standalone=[source, role])


_h62_data_shared('register_source_role')(H62_REMAINING_DATA_KIND, h62_remaining_data_root, late=True)
_h62_data_shared('FORM_CONTROLS').append(h62_remaining_data_controls)


# H3066 / O-H3021-MISSING-DRIVER-ROOTS: standalone source roles run before
# add_declared_test_runners. This explicit consumer section runs afterwards;
# it does not invent, promote or reclassify the prerequisite driver root.
# Rows have exactly the existing H3021 role schema and reviewed tuple pins.
# Use this section instead of standalone for a driver supplied by that later
# phase (semantic-policy.json); absence of rows changes no classifications.
H62_REMAINING_DATA_SECTION = 'h62_remaining_data_inputs'


def h62_remaining_data_inputs(classifier, graph, catalog, rows):
    # Normalize identical rows, and reject cross-section overlap: standalone
    # declarations have already run and cannot see this section for supersession.
    # Within this section current declarations supersede historical ones as usual.
    # No ordering authority or provenance is gained from another consumer row.
    rows = _h62_data_shared('merge_fragment_entries')(H62_REMAINING_DATA_SECTION, [], rows)
    if any(row['path'] == entry.get('path') for row in rows for entry in catalog['standalone']):
        raise ValueError('conflicting standalone and H62 remaining data consumer definitions')
    local = dict(catalog, standalone=catalog['standalone'] + rows)
    for row in rows:
        h62_remaining_data_root(classifier, graph, local, row)


def h62_remaining_data_input_controls(env):
    """Exercise the real post-unittest phase, without executing the unittest."""
    global H62_REMAINING_DATA_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    driver = 'tests/remaining_data_late_test.py'
    target = 'tests/remaining_data_late.json'
    text = ('import unittest\nclass T(unittest.TestCase):\n'
            ' def test_missing_external(self): raise RuntimeError("must not execute")\n'
            'if __name__ == "__main__": unittest.main()\n')
    repo = commit({driver: text, target: '{}\n'}, 'H62 post-unittest data source')
    role = dict(kind=H62_REMAINING_DATA_KIND, path=target, source_blob=blob(repo, target),
                input_revision=repo.ref, command=['python3', '-B', driver],
                driver=dict(path=driver, blob=blob(repo, driver), line=4),
                bindings=[dict(path=driver, blob=blob(repo, driver), line=3)],
                operation='synthetic-conditional-data-read', purpose='Source only after declared unittest roots.')
    routes = lambda *rows: {H62_REMAINING_DATA_SECTION: list(rows)}
    saved = H62_REMAINING_DATA_REVIEWED
    try:
        H62_REMAINING_DATA_REVIEWED = frozenset({_h62_data_key(role)})
        baseline, base_rows = run(repo)
        assert base_rows[target]['class'] != 'keep'
        assert _h62_data_entry_root(type('H62LateRoots', (), {'roots': baseline['entry_points']})(),
                                   driver, role['driver']['blob'])
        rejected(repo, 'lacks kept driver source', standalone=[role])
        model, rows = run(repo, routes(role))
        identity = H62_REMAINING_DATA_PREFIX + target
        root = model['entry_points'][identity]
        assert rows[target]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert {k: v for k, v in model['entry_points'].items() if k != identity} == baseline['entry_points']
        assert all(_h62_data_shared('canonical')(row) == _h62_data_shared('canonical')(base_rows[path])
                   for path, row in rows.items() if path != target)
        graph = env['classifier']['Graph'](repo)
        graph.roots.update(model['entry_points'])
        assert _h62_data_shared('_anchor_root')(graph, identity,
            [dict(path=target, blob=role['source_blob'], line=1)]) == (None, None)
        for change, message in (({'operation': 'unreviewed'}, 'unreviewed H62'),
                                ({'command': ['python3', driver]}, 'unsupported H62'),
                                ({'source_blob': '0' * 40}, 'unreviewed H62'),
                                ({'bindings': []}, 'unreviewed H62'),
                                ({'input_revision': 'HEAD'}, 'full commit revision'),
                                ({'extra': True}, 'invalid H62')):
            rejected(repo, message, routes(dict(role, **change)))
        duplicate_model, _ = run(repo, routes(role, dict(role)))
        assert _h62_data_shared('canonical')(duplicate_model) == _h62_data_shared('canonical')(model)
        rejected(repo, 'conflicting', routes(role, dict(role, purpose='Other purpose.')))
        later = commit({'tests/remaining_data_unrelated.txt': 'later\n'}, 'H62 post-unittest historical')
        assert run(later, routes(role))[1][target]['class'] == 'keep'
        rejected(later, 'conflicting standalone', routes(role), standalone=[role])
        current = dict(role, input_revision=later.ref, purpose='Current source declaration.')
        for ordered in ((role, current), (current, role)):
            superseded, _ = run(later, routes(*ordered))
            assert superseded['entry_points'][identity]['source_declaration_revision'] == later.ref
            assert superseded['entry_points'][identity]['purpose'] == current['purpose']
        assert run(later, standalone=[role])[1][target]['class'] != 'keep'
        changed = commit({driver: text + '# changed\n'}, 'H62 post-unittest stale driver')
        assert run(changed, routes(role))[1][target]['class'] != 'keep'
        rejected(changed, 'source mismatch', routes(dict(role, input_revision=changed.ref)))
        # An import/derived root cannot replace the missing direct entry root,
        # even when supplied by another post-root consumer.
        graph = env['classifier']['Graph'](repo)
        graph.roots['imported'] = dict(path=driver, command='python3 -B ' + driver,
                                       source_blob=role['driver']['blob'], derived_from='other')
        try: h62_remaining_data_inputs(env['classifier'], graph, {'standalone': []}, [role])
        except ValueError as error: assert 'lacks kept driver source' in str(error)
        else: raise AssertionError('post-root consumer promoted an import')
    finally:
        H62_REMAINING_DATA_REVIEWED = saved


_h62_data_shared('register_consumer_section')(
    H62_REMAINING_DATA_SECTION, ('path', 'input_revision'), False, h62_remaining_data_inputs)
_h62_data_shared('FORM_CONTROLS').append(h62_remaining_data_input_controls)
