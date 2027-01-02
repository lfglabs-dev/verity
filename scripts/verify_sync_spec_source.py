#!/usr/bin/env python3
"""Authoritative verify workflow sync spec.

Edit this module and regenerate `verify_sync_spec.json` via
`python3 scripts/generate_verify_sync_spec.py` instead of hand-editing the JSON artifact.
"""

from __future__ import annotations

import copy

SPEC = {'check_only_paths': ['.github/workflows/**',
                      '.github/ISSUE_TEMPLATE/**',
                      'artifacts/**',
                      'artifacts/*',
                      'docs/**',
                      'docs-site/**',
                      'Makefile',
                      'README.md'],
 'build_paths': ['.github/actions/**',
                 '.github/workflows/verify.yml',
                 'Verity/**',
                 'Verity.lean',
                 'Compiler/**',
                 'Compiler.lean',
                 'Contracts/**',
                 'Contracts.lean',
                 'examples/**',
                 'packages/**',
                 'lakefile.lean',
                 'lake-manifest.json',
                 'lean-toolchain'],
 'compiler_paths': ['.github/actions/**',
                    '.github/workflows/verify.yml',
                    'Verity/**',
                    '!Verity/Proofs/**',
                    'Compiler/**',
                    '!Compiler/Proofs/**',
                    'Compiler.lean',
                    'Contracts/**',
                    '!Contracts/**/Proofs/**',
                    'Contracts.lean',
                    'examples/**',
                    'packages/**',
                    'test/**',
                    'scripts/check_gas.py',
                    'scripts/check_patch_gas_delta.py',
                    'scripts/check_selectors.py',
                    'scripts/check_yul.py',
                    'scripts/keccak256.py',
                    'scripts/lean_cc_ccache_clang.sh',
                    'scripts/property_utils.py',
                    'lakefile.lean',
                    'lake-manifest.json',
                    'lean-toolchain',
                    'foundry.toml'],
 'expected_push_branches': ['main'],
 'expected_trigger_keys': ['push', 'pull_request', 'workflow_dispatch'],
 'require_workflow_dispatch': True,
 'expected_jobs': ['closed-pr-cleanup',
                   'changes',
                   'checks',
                   'timeout-watchdog',
                   'build',
                   'build-audits',
                   'build-compiler-binaries',
                   'compiler-audits',
                   'compiler-regressions',
                   'lean-profile',
                   'foundry-gas-calibration',
                   'foundry',
                   'foundry-patched',
                   'foundry-multi-seed',
                   'failure-hints'],
 'heavy_runner_jobs': ['build',
                       'build-compiler-binaries',
                       'compiler-regressions',
                       'lean-profile'],
 'medium_runner_jobs': ['build-audits',
                        'compiler-audits',
                        'foundry-gas-calibration',
                        'foundry',
                        'foundry-patched',
                        'foundry-multi-seed'],
 'expected_job_needs': {'closed-pr-cleanup': [],
                        'changes': [],
                        'checks': ['changes'],
                        'timeout-watchdog': ['checks'],
                        'build': ['changes'],
                        'build-audits': ['changes', 'checks', 'build'],
                        'build-compiler-binaries': ['changes', 'checks', 'build'],
                        'compiler-audits': ['changes',
                                            'checks',
                                            'build',
                                            'build-compiler-binaries'],
                        'compiler-regressions': ['changes',
                                                 'checks',
                                                 'build',
                                                 'build-compiler-binaries'],
                        'lean-profile': ['changes', 'build'],
                        'foundry-gas-calibration': ['changes',
                                                    'build-compiler-binaries'],
                        'foundry': ['changes', 'build-compiler-binaries'],
                        'foundry-patched': ['changes',
                                            'build-compiler-binaries'],
                        'foundry-multi-seed': ['changes',
                                               'build-compiler-binaries'],
                        'failure-hints': ['checks',
                                          'build',
                                          'build-audits',
                                          'build-compiler-binaries',
                                          'compiler-audits',
                                          'compiler-regressions',
                                          'foundry-gas-calibration',
                                          'foundry',
                                          'foundry-patched',
                                          'foundry-multi-seed']},
 'expected_job_if_conditions': {'closed-pr-cleanup': "github.event_name == 'pull_request' && "
                                                     "github.event.action == 'closed'",
                                'changes': "github.event_name != 'pull_request' || "
                                           "github.event.action != 'closed'",
                                'checks': "github.event_name != 'pull_request' || "
                                          "github.event.action != 'closed'",
                                'timeout-watchdog': "needs.checks.result == 'success' && "
                                                    "!(github.event_name == 'schedule' || "
                                                    "(github.event_name == 'workflow_dispatch' "
                                                    '&& inputs.clean_build))',
                                'build': "needs.changes.outputs.build == 'true'",
                                'build-audits': "needs.checks.result == 'success' && "
                                                "needs.build.result == 'success' && "
                                                "needs.changes.outputs.build == 'true'",
                                'build-compiler-binaries': "needs.checks.result == 'success' && "
                                                           "needs.build.result == 'success' && "
                                                           "needs.changes.outputs.compiler == "
                                                           "'true'",
                                'compiler-audits': "needs.checks.result == 'success' && "
                                                   "needs.build.result == 'success' && "
                                                   "needs.build-compiler-binaries.result == "
                                                   "'success' && "
                                                   "needs.changes.outputs.compiler == 'true'",
                                'compiler-regressions': "needs.checks.result == 'success' && "
                                                        "needs.build.result == 'success' && "
                                                        "needs.build-compiler-binaries.result == "
                                                        "'success' "
                                                        '&& needs.changes.outputs.compiler == '
                                                        "'true'",
                                'lean-profile': "github.event_name == 'workflow_dispatch' && "
                                                "inputs.lean_profile && "
                                                "needs.changes.outputs.build == 'true' && "
                                                "needs.build.result == 'success'",
                                'foundry-gas-calibration': 'needs.changes.outputs.compiler == '
                                                           "'true' && (github.event_name != "
                                                           "'pull_request' || "
                                                           'github.event.pull_request.draft == '
                                                           'false)',
                                'foundry': "needs.changes.outputs.compiler == 'true' && "
                                           "(github.event_name != 'pull_request' || "
                                           'github.event.pull_request.draft == false)',
                                'foundry-patched': "needs.changes.outputs.compiler == 'true' && "
                                                   "(github.event_name != 'pull_request' || "
                                                   'github.event.pull_request.draft == false)',
                                'foundry-multi-seed': "needs.changes.outputs.compiler == 'true' && "
                                                      "github.event_name != 'pull_request'",
                                'failure-hints': "always() && github.event_name == 'pull_request' "
                                                 "&& contains(join(needs.*.result, ','), "
                                                 "'failure')"},
 'expected_job_runs_on': {'closed-pr-cleanup': 'ubuntu-latest',
                          'changes': 'ubuntu-latest',
                          'checks': 'ubuntu-latest',
                          'timeout-watchdog': 'ubuntu-latest',
                          'build': 'lean-auto-min8c-max16c-min16g-max32g-ubuntu-2604',
                          'build-audits': 'lean-8vcpu-ubuntu-2604',
                          'build-compiler-binaries': 'lean-auto-max8c-max16g-ubuntu-2604',
                          'compiler-audits': 'lean-8vcpu-ubuntu-2604',
                          'compiler-regressions': 'lean-auto-max8c-max16g-ubuntu-2604',
                          'lean-profile': 'lean-auto-max8c-max16g-ubuntu-2604',
                          'foundry-gas-calibration': 'lean-8vcpu-ubuntu-2604',
                          'foundry': 'lean-8vcpu-ubuntu-2604',
                          'foundry-patched': 'lean-8vcpu-ubuntu-2604',
                          'foundry-multi-seed': 'lean-8vcpu-ubuntu-2604',
                          'failure-hints': 'ubuntu-latest'},
 'expected_job_timeouts': {'closed-pr-cleanup': 5,
                           'changes': 5,
                           'checks': 45,
                           'timeout-watchdog': 5,
                           'build': 120,
                           'build-audits': 45,
                           'build-compiler-binaries': 360,
                           'compiler-audits': 45,
                           'compiler-regressions': "${{ fromJSON((github.event_name == 'schedule' || (github.event_name == 'workflow_dispatch' && inputs.clean_build)) && '150' || '90') }}",
                           'lean-profile': 45,
                           'foundry-gas-calibration': 15,
                           'foundry': 30,
                           'foundry-patched': 60,
                           'foundry-multi-seed': 75},
 'expected_job_strategy_fail_fast': {'foundry': False, 'foundry-multi-seed': False},
 'expected_job_strategy_max_parallel': {'import-mutations': None,
                                        'foundry': None,
                                        'foundry-multi-seed': None},
 'expected_job_outputs': {'changes': {'code': '${{ steps.effective.outputs.code }}',
                                      'build': '${{ steps.effective.outputs.build }}',
                                      'compiler': '${{ steps.effective.outputs.compiler }}'}},
 'expected_job_permissions': {'closed-pr-cleanup': {'actions': 'write', 'contents': 'read'},
                              'checks': {'contents': 'read'},
                              'timeout-watchdog': {'actions': 'read', 'contents': 'read'},
                              'failure-hints': {'contents': 'read', 'pull-requests': 'write'}},
 'expected_workflow_permissions': {'contents': 'read'},
 'expected_workflow_concurrency': {'group': "${{ github.workflow }}-${{ github.event_name == 'pull_request' && github.event.action == 'closed' && format('closed-pr-cleanup-{0}-{1}', github.event.pull_request.number, github.run_id) || (github.event_name == 'pull_request' && format('pr-{0}', github.event.pull_request.number) || (github.event_name == 'schedule' && format('schedule-{0}', github.ref) || github.ref)) }}",
                                   'cancel-in-progress': "${{ (github.event_name == 'pull_request' && github.event.action != 'closed') || (github.event_name == 'push' && !startsWith(github.ref, 'refs/tags/')) }}"},
 'expected_workflow_env': {'SOLC_VERSION': '0.8.33',
                           'SOLC_URL': 'https://binaries.soliditylang.org/linux-amd64/solc-linux-amd64-v0.8.33+commit.64118f21',
                           'SOLC_SHA256': '1274e5c4621ae478090c5a1f48466fd3c5f658ed9e14b15a0b213dc806215468',
                           'VERIFY_CLEAN_BUILD': "${{ (github.event_name == 'schedule' || (github.event_name == 'workflow_dispatch' && inputs.clean_build)) && 'true' || 'false' }}",
                           'VERIFY_FORCE_FULL_RUN': "${{ (github.event_name == 'schedule' || (github.event_name == 'workflow_dispatch' && inputs.force_full_run)) && 'true' || 'false' }}",
                           'VERIFY_USE_STICKY_DISKS': "${{ (github.event_name == 'schedule' || (github.event_name == 'workflow_dispatch' && inputs.clean_build)) && 'false' || 'true' }}",
                           'VERIFY_DISABLE_LAKE_CACHE_RESTORE': "${{ (github.event_name == 'schedule' || (github.event_name == 'workflow_dispatch' && inputs.clean_build)) && 'true' || 'false' }}",
                           'VERIFY_CACHE_BUCKET': "${{ github.event_name == 'pull_request' && format('pr-{0}', github.event.pull_request.number) || format('ref-{0}', github.ref_name) }}",
                           'VERIFY_MAIN_CACHE_BUCKET': 'ref-main',
                           'VERIFY_LOCAL_ARTIFACT_ROOT': '/srv/verity-ci-cache/artifacts'},
 'build_compiler_job_names': ['build-compiler-binaries'],
 'expected_step_contracts': {'changes': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803'},
                                         {'id': 'filter', 'uses': 'dorny/paths-filter@ceb8a2b8f2d89434be7ff52d3de7ec3738c5cc9d'},
                                         {'id': 'effective',
                                          'name': 'Resolve effective change flags',
                                          'run': 'if [ "$FORCE_FULL_RUN" = "true" ]; then\n'
                                                 '  code=true\n'
                                                 '  build=true\n'
                                                 '  compiler=true\n'
                                                 'else\n'
                                                 '  code="$CODE_CHANGED"\n'
                                                 '  build="$BUILD_CHANGED"\n'
                                                 '  compiler="$COMPILER_CHANGED"\n'
                                                 'fi\n'
                                                 '\n'
                                                 '{\n'
                                                 '  echo "code=$code"\n'
                                                 '  echo "build=$build"\n'
                                                 '  echo "compiler=$compiler"\n'
                                                 '} >> "$GITHUB_OUTPUT"',
                                          'env': {'FORCE_FULL_RUN': '${{ env.VERIFY_FORCE_FULL_RUN }}',
                                                  'CODE_CHANGED': '${{ steps.filter.outputs.code }}',
                                                  'BUILD_CHANGED': '${{ steps.filter.outputs.build }}',
                                                  'COMPILER_CHANGED': '${{ steps.filter.outputs.compiler }}'}}],
                             'checks': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                         'with': {'path': 'checks-${{ github.run_id }}-${{ github.run_attempt }}'}},
                                        {'name': 'Materialize reused checkout',
                                         'run': 'git reset --hard HEAD'},
                                        {'name': 'Run all checks', 'run': 'make check'}],
                             'timeout-watchdog': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                                   'with': {'path': 'watchdog-${{ github.run_id }}-${{ github.run_attempt }}'}},
                                                  {'name': 'Warn on timeout-risk trend',
                                                   'env': {'GH_TOKEN': '${{ github.token }}'},
                                                   'run': 'python3 scripts/ci_timeout_watchdog.py '
                                                          '\\\n'
                                                          '  --repo ${{ github.repository }} \\\n'
                                                          '  --workflow verify.yml \\\n'
                                                          '  --branch ${{ '
                                                          'github.event.pull_request.base.ref || '
                                                          'github.ref_name }}'}],
                             'build': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                        'with': {'submodules': 'recursive'}},
                                       {'name': 'Materialize reused checkout',
                                        'run': 'git reset --hard HEAD'},
                                       {'name': 'Cleanup stale local artifacts',
                                        'run': 'cleanup_script="${RUNNER_TEMP}/ci-local-persistence-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}.sh"\n'
                                               'git show HEAD:scripts/ci_local_persistence.sh > "${cleanup_script}"\n'
                                               'chmod +x "${cleanup_script}"\n'
                                               '"${cleanup_script}" cleanup --max-age-hours 24'},
                                       {'name': 'Rematerialize checkout after cleanup',
                                        'run': 'git reset --hard HEAD'},
                                       {'name': 'Setup Lean',
                                        'uses': './.github/actions/setup-lean',
                                        'with': {'cache-key-prefix': 'lake',
                                                 'use-sticky-disks': '${{ env.VERIFY_USE_STICKY_DISKS }}',
                                                 'sticky-disk-key-prefix': 'verify',
                                                 'use-build-sticky-disk': '${{ env.VERIFY_USE_STICKY_DISKS }}',
                                                 'build-sticky-disk-key': "verify-build-base-${{ env.VERIFY_CACHE_BUCKET }}-${{ runner.os }}-${{ hashFiles('lean-toolchain') }}-${{ hashFiles('lakefile.lean') }}-${{ hashFiles('lake-manifest.json') }}-${{ hashFiles('Verity/Core.lean') }}",
                                                 'disable-lake-cache-restore': '${{ env.VERIFY_DISABLE_LAKE_CACHE_RESTORE }}',
                                                 'cache-primary-key': 'lake-${{ runner.os }}-${{ '
                                                                      "hashFiles('lean-toolchain') "
                                                                      '}}-${{ '
                                                                      "hashFiles('lakefile.lean') "
                                                                      '}}-${{ '
                                                                      "hashFiles('lake-manifest.json') "
                                                                      '}}-${{ github.run_id }}'}},
                                       {'name': 'Prebuild shared audit Lean targets',
                                        'run': 'set +e\n'
                                               'lake build PrintAxioms 2>&1 | tee -a lake-build.log\n'
                                               'build_status=${PIPESTATUS[0]}\n'
                                               'if [ "${build_status}" -ne 0 ]; then\n'
                                               "  diagnostics=\"$(grep -E 'error:|unsolved goals|declaration uses|failed to synthesize|maximum recursion depth' lake-build.log | tail -80)\"\n"
                                               "  diagnostics=\"${diagnostics//'%'/'%25'}\"\n"
                                               "  diagnostics=\"${diagnostics//$'\\n'/'%0A'}\"\n"
                                               "  diagnostics=\"${diagnostics//$'\\r'/'%0D'}\"\n"
                                               '  echo "::error title=PrintAxioms prebuild diagnostics::${diagnostics}"\n'
                                               '  exit "${build_status}"\n'
                                               'fi'},
                                       {'name': 'Upload prepared Lean workspace build',
                                        'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a',
                                        'with': {'name': 'lean-workspace-build',
                                                 'path': 'lean-workspace-build.tar.zst'}},
                                       {'name': 'Save current run Lake cache',
                                        'uses': 'actions/cache/save@caa296126883cff596d87d8935842f9db880ef25',
                                        'if': "success() && needs.changes.outputs.build == 'true' "
                                              "&& steps.setup-lean.outputs.using-sticky-disks != "
                                              "'true'",
                                        'with': {'path': '.lake',
                                                 'key': 'lake-${{ runner.os }}-${{ '
                                                        "hashFiles('lean-toolchain') }}-${{ "
                                                        "hashFiles('lakefile.lean') }}-${{ "
                                                        "hashFiles('lake-manifest.json') }}-${{ "
                                                        'github.run_id }}'}},
                                       {'name': 'Save Lake packages cache',
                                        'uses': 'actions/cache/save@caa296126883cff596d87d8935842f9db880ef25',
                                        'if': "success() && needs.changes.outputs.build == 'true' "
                                              "&& steps.setup-lean.outputs.using-sticky-disks != "
                                              "'true' && "
                                              "steps.setup-lean.outputs.cache-hit != 'true'",
                                        'with': {'path': '.lake',
                                                 'key': 'lake-${{ runner.os }}-${{ '
                                                        "hashFiles('lean-toolchain') }}-${{ "
                                                        "hashFiles('lakefile.lean') }}-${{ "
                                                        "hashFiles('lake-manifest.json') }}"}}],
                             'build-audits': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                               'with': {'submodules': 'recursive'}},
                                              {'name': 'Setup Lean',
                                               'uses': './.github/actions/setup-lean',
                                               'with': {'cache-key-prefix': 'lake',
                                                        'use-sticky-disks': '${{ env.VERIFY_USE_STICKY_DISKS }}',
                                                        'sticky-disk-key-prefix': 'verify',
                                                        'disable-lake-cache-restore': '${{ env.VERIFY_DISABLE_LAKE_CACHE_RESTORE }}',
                                                        'cache-primary-key': 'lake-${{ runner.os '
                                                                             '}}-${{ '
                                                                             "hashFiles('lean-toolchain') "
                                                                             '}}-${{ '
                                                                             "hashFiles('lakefile.lean') "
                                                                             '}}-${{ '
                                                                             "hashFiles('lake-manifest.json') "
                                                                             '}}-${{ github.run_id '
                                                                             '}}'}},
                                              {'name': 'Restore prepared Lean workspace build (local)',
                                               'env': {'TURBO_LEAN': '${{ steps.turbo-lean.outputs.binary }}'},
                                               'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-build \\\n  --timeout 60'},
                                               {'name': 'Download prepared Lean workspace build',
                                               'if': "steps.local-restore-lean-workspace.outcome != 'success'",
                                               'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                               'with': {'name': 'lean-workspace-build'}},
                                              {'name': 'Upload axiom dependency report',
                                               'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a',
                                               'with': {'name': 'axiom-dependency-report',
                                                        'path': 'axiom-report.md\n'
                                                                'axiom-report-raw.log'}}],
                             'build-compiler-binaries': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                                          'with': {'submodules': 'recursive'}},
                                                         {'name': 'Setup Lean',
                                                          'uses': './.github/actions/setup-lean',
                                                          'with': {'cache-key-prefix': 'lake-compiler',
                                                                   'use-sticky-disks': '${{ env.VERIFY_USE_STICKY_DISKS }}',
                                                                   'sticky-disk-key-prefix': 'verify-compiler',
                                                                   'use-build-sticky-disk': '${{ env.VERIFY_USE_STICKY_DISKS }}',
                                                                   'build-sticky-disk-key': "verify-build-compiler-${{ env.VERIFY_CACHE_BUCKET }}-${{ runner.os }}-${{ hashFiles('lean-toolchain') }}-${{ hashFiles('lakefile.lean') }}-${{ hashFiles('lake-manifest.json') }}",
                                                                   'disable-lake-cache-restore': '${{ env.VERIFY_DISABLE_LAKE_CACHE_RESTORE }}',
                                                                   'cache-primary-key': 'lake-${{ runner.os '
                                                                                        '}}-${{ '
                                                                                        "hashFiles('lean-toolchain') "
                                                                                        '}}-${{ '
                                                                                        "hashFiles('lakefile.lean') "
                                                                                        '}}-${{ '
                                                                                        "hashFiles('lake-manifest.json') "
                                                                                        '}}-${{ '
                                                                                        'github.run_id '
                                                                                        '}}',
                                                                   'cache-extra-restore-keys': 'lake-${{ '
                                                                                               'runner.os '
                                                                                               '}}-${{ '
                                                                                               "hashFiles('lean-toolchain') "
                                                                                               '}}-${{ '
                                                                                               "hashFiles('lakefile.lean') "
                                                                                               '}}-${{ '
                                                                                               "hashFiles('lake-manifest.json') "
                                                                                               '}}-${{ '
                                                                                               'github.run_id '
                                                                                               '}}'}},
                                                         {'name': 'Restore prepared Lean workspace build (local)',
                                                          'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-build \\\n  --timeout 60'},
                                                         {'name': 'Download prepared Lean workspace build',
                                                          'if': "steps.local-restore-lean-workspace.outcome != 'success'",
                                                          'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                                          'with': {'name': 'lean-workspace-build'}},
                                                         {'name': 'Restore compiler ccache fallback cache',
                                                          'uses': 'actions/cache/restore@caa296126883cff596d87d8935842f9db880ef25',
                                                          'with': {'path': '${{ runner.temp }}/compiler-ccache-cache',
                                                                   'key': 'compiler-ccache-cache-${{ '
                                                                          'env.VERIFY_CACHE_BUCKET '
                                                                          '}}-${{ runner.os '
                                                                          '}}-${{ '
                                                                          "hashFiles('lean-toolchain') "
                                                                          '}}-${{ '
                                                                          "hashFiles('lakefile.lean') "
                                                                          '}}-${{ '
                                                                          "hashFiles('lake-manifest.json') "
                                                                          '}}-${{ github.run_id }}'}},
                                                         {'name': 'Upload compiler workspace build',
                                                          'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a',
                                                          'with': {'name': 'lean-workspace-compiler-build',
                                                                   'path': 'lean-workspace-compiler-build.tar.zst'}},
                                                         {'name': 'Save compiler ccache fallback cache',
                                                          'uses': 'actions/cache/save@caa296126883cff596d87d8935842f9db880ef25',
                                                          'if': "always() && steps.stage-ccache.outputs.staged == 'true'",
                                                          'with': {'path': '${{ runner.temp }}/compiler-ccache-cache',
                                                                   'key': 'compiler-ccache-cache-${{ '
                                                                          'env.VERIFY_CACHE_BUCKET '
                                                                          '}}-${{ runner.os '
                                                                          '}}-${{ '
                                                                          "hashFiles('lean-toolchain') "
                                                                          '}}-${{ '
                                                                          "hashFiles('lakefile.lean') "
                                                                          '}}-${{ '
                                                                          "hashFiles('lake-manifest.json') "
                                                                          '}}-${{ github.run_id }}'}},
                                                         {'name': 'Save Lake compiler cache',
                                                          'uses': 'actions/cache/save@caa296126883cff596d87d8935842f9db880ef25',
                                                          'if': 'always() && '
                                                                "steps.setup-lean.outputs.using-sticky-disks "
                                                                "!= 'true'",
                                                          'with': {'path': '.lake',
                                                                   'key': 'lake-compiler-${{ runner.os '
                                                                          '}}-${{ '
                                                                          "hashFiles('lean-toolchain') "
                                                                          '}}-${{ '
                                                                          "hashFiles('lakefile.lean') "
                                                                          '}}-${{ '
                                                                          "hashFiles('lake-manifest.json') "
                                                                          '}}-${{ github.run_id }}'}}],
                             'compiler-audits': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                                  'with': {'submodules': 'recursive'}},
                                                 {'name': 'Setup Lean',
                                                  'uses': './.github/actions/setup-lean',
                                                  'with': {'cache-key-prefix': 'lake-compiler',
                                                           'use-sticky-disks': '${{ env.VERIFY_USE_STICKY_DISKS }}',
                                                           'sticky-disk-key-prefix': 'verify-compiler',
                                                           'disable-lake-cache-restore': '${{ env.VERIFY_DISABLE_LAKE_CACHE_RESTORE }}',
                                                           'cache-primary-key': 'lake-compiler-${{ '
                                                                                'runner.os }}-${{ '
                                                                                "hashFiles('lean-toolchain') "
                                                                                '}}-${{ '
                                                                                "hashFiles('lakefile.lean') "
                                                                                '}}-${{ '
                                                                                "hashFiles('lake-manifest.json') "
                                                                                '}}-${{ github.run_id '
                                                                                '}}',
                                                           'cache-extra-restore-keys': 'lake-${{ '
                                                                                       'runner.os '
                                                                                       '}}-${{ '
                                                                                       "hashFiles('lean-toolchain') "
                                                                                       '}}-${{ '
                                                                                       "hashFiles('lakefile.lean') "
                                                                                       '}}-${{ '
                                                                                       "hashFiles('lake-manifest.json') "
                                                                                       '}}-${{ '
                                                                                       'github.run_id '
                                                                                       '}}'}},
                                                 {'name': 'Restore prepared Lean workspace build (local)',
                                                  'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-build \\\n  --timeout 60'},
                                                 {'name': 'Download prepared Lean workspace build',
                                                  'if': "steps.local-restore-lean-workspace.outcome != 'success'",
                                                  'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                                  'with': {'name': 'lean-workspace-build'}},
                                                 {'name': 'Restore compiler workspace build (local)',
                                                  'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-compiler-build \\\n  --timeout 60'},
                                                 {'name': 'Download compiler workspace build',
                                                  'if': "steps.local-restore-compiler-workspace.outcome != 'success'",
                                                  'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                                  'with': {'name': 'lean-workspace-compiler-build'}},
                                                 {'name': 'Setup solc',
                                                  'uses': './.github/actions/setup-solc'}],
                             'compiler-regressions': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                                       'with': {'submodules': 'recursive'}},
                                                      {'name': 'Setup Lean',
                                                       'uses': './.github/actions/setup-lean',
                                                       'with': {'cache-key-prefix': 'lake-compiler',
                                                                'use-sticky-disks': '${{ env.VERIFY_USE_STICKY_DISKS }}',
                                                                'sticky-disk-key-prefix': 'verify-compiler',
                                                                'disable-lake-cache-restore': '${{ env.VERIFY_DISABLE_LAKE_CACHE_RESTORE }}',
                                                                'cache-primary-key': 'lake-compiler-${{ '
                                                                                     'runner.os '
                                                                                     '}}-${{ '
                                                                                     "hashFiles('lean-toolchain') "
                                                                                     '}}-${{ '
                                                                                     "hashFiles('lakefile.lean') "
                                                                                     '}}-${{ '
                                                                                     "hashFiles('lake-manifest.json') "
                                                                                     '}}-${{ '
                                                                                     'github.run_id '
                                                                                     '}}',
                                                                'cache-extra-restore-keys': 'lake-${{ '
                                                                                            'runner.os '
                                                                                            '}}-${{ '
                                                                                            "hashFiles('lean-toolchain') "
                                                                                            '}}-${{ '
                                                                                            "hashFiles('lakefile.lean') "
                                                                                            '}}-${{ '
                                                                                            "hashFiles('lake-manifest.json') "
                                                                                            '}}-${{ '
                                                                                            'github.run_id '
                                                                                            '}}'}},
                                                      {'name': 'Restore prepared Lean workspace build (local)',
                                                       'env': {'TURBO_LEAN': '${{ steps.turbo-lean.outputs.binary }}'},
                                                       'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-build \\\n  --timeout 60'},
                                                      {'name': 'Download prepared Lean workspace build',
                                                       'if': "steps.local-restore-lean-workspace.outcome != 'success'",
                                                       'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                                       'with': {'name': 'lean-workspace-build'}},
                                                      {'name': 'Restore compiler workspace build (local)',
                                                       'env': {'TURBO_LEAN': '${{ steps.turbo-lean.outputs.binary }}'},
                                                       'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-compiler-build \\\n  --timeout 60'},
                                                      {'name': 'Download compiler workspace build',
                                                       'if': "steps.local-restore-compiler-workspace.outcome != 'success'",
                                                       'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                                       'with': {'name': 'lean-workspace-compiler-build'}},
                                                       {'name': 'Build compiler CLI regression executable',
                                                        'if': 'matrix.shard == 0',
                                                        'run': 'lean_path="$PWD/.lake/build/lib/lean"\n'
                                                               'for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do\n'
                                                               '  [ -d "$d" ] && lean_path="${lean_path}:$d"\n'
                                                               'done\n'
                                                               'mkdir -p .lake/build/lib/lean/Contracts .lake/build/lib/lean/Compiler\n'
                                                               'for smoke in ProxyUpgradeabilityMacroSmoke ProxyUpgradeabilityLayoutCompatibleSmoke ProxyUpgradeabilityLayoutIncompatibleSmoke; do\n'
                                                               '  LEAN_PATH="${lean_path}" stdbuf -oL -eL lean --root=. -o ".lake/build/lib/lean/Contracts/${smoke}.olean" "Contracts/${smoke}.lean"\n'
                                                               'done\n'
                                                               'LEAN_PATH="${lean_path}" stdbuf -oL -eL lean --root=. -o .lake/build/lib/lean/Compiler/TempReuseAndLinkerTest.olean Compiler/TempReuseAndLinkerTest.lean\n'
                                                               'LEAN_PATH="${lean_path}" stdbuf -oL -eL lean --root=. -o .lake/build/lib/lean/Compiler/MainTest.olean Compiler/MainTest.lean\n'
                                                               'LEAN_PATH="${lean_path}" stdbuf -oL -eL lean --root=. -o .lake/build/lib/lean/Compiler/MainTestRunner.olean Compiler/MainTestRunner.lean'},
                                          {'name': 'Run compiler CLI regression module',
                                           'if': 'matrix.shard == 0',
                                           'run': 'lean_path="$PWD/.lake/build/lib/lean"\n'
                                                  'for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do\n'
                                                  '  [ -d "$d" ] && lean_path="${lean_path}:$d"\n'
                                                  'done\n'
                                                  'for phase in flags compile gates mechanics; do\n'
                                                  '  echo "::group::compiler-main-test $phase"\n'
                                                  '  LEAN_PATH="${lean_path}" stdbuf -oL -eL lean --run '
                                                  'Compiler/MainTestRunner.lean "$phase"\n'
                                                  '  echo "::endgroup::"\n'
                                                  'done'},
                                                       {'name': 'Build CompilationModel feature '
                                                                'regression module',
                                                                'if': 'matrix.shard == 0',
                                                                'run': 'lean_path="$PWD/.lake/build/lib/lean"\n'
                                                                       'for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do\n'
                                                                       '  [ -d "$d" ] && lean_path="${lean_path}:$d"\n'
                                                                       'done\n'
                                                                       'LEAN_PATH="${lean_path}" stdbuf -oL -eL lean --root=. -o .lake/build/lib/lean/Compiler/CompilationModelFeatureTest.olean Compiler/CompilationModelFeatureTest.lean'},
                                                       {'name': 'Build four-features regression module',
                                                        'if': 'matrix.shard == 0',
                                                        'run': 'lean_path="$PWD/.lake/build/lib/lean"\n'
                                                               'for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do\n'
                                                               '  [ -d "$d" ] && lean_path="${lean_path}:$d"\n'
                                                               'done\n'
                                                               'LEAN_PATH="${lean_path}" stdbuf -oL -eL lean --root=. -o .lake/build/lib/lean/Compiler/FourFeaturesTest.olean Compiler/FourFeaturesTest.lean'},
                                                       {'name': 'Build panic-code regression module',
                                                        'if': 'matrix.shard == 0',
                                                        'run': 'lean_path="$PWD/.lake/build/lib/lean"\n'
                                                               'for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do\n'
                                                               '  [ -d "$d" ] && lean_path="${lean_path}:$d"\n'
                                                               'done\n'
                                                               'LEAN_PATH="${lean_path}" stdbuf -oL -eL lean --root=. -o .lake/build/lib/lean/Compiler/PanicCodeRegressionTest.olean Compiler/PanicCodeRegressionTest.lean'}],
                             'lean-profile': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803'},
                                             {'name': 'Setup Lean',
                                              'uses': './.github/actions/setup-lean',
                                               'with': {'use-sticky-disks': '${{ env.VERIFY_USE_STICKY_DISKS }}',
                                                        'sticky-disk-key-prefix': 'verify',
                                                        'disable-lake-cache-restore': '${{ env.VERIFY_DISABLE_LAKE_CACHE_RESTORE }}'}}],
                             'foundry-gas-calibration': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                                          'with': {'submodules': 'recursive'}},
                                                         {'name': 'Setup Foundry environment',
                                                          'uses': './.github/actions/setup-foundry'}],
                             'foundry': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                          'with': {'submodules': 'recursive'}},
                                         {'name': 'Restore compiler binaries (local)',
                                          'run': 'source_dir="${VERIFY_LOCAL_ARTIFACT_ROOT}/${{ github.run_id }}/verity-compiler-binaries"\nif [ -f "$source_dir/.ready" ]; then\n  mkdir -p compiler/bin\n  cp -a "$source_dir/." compiler/bin/\n  rm -f compiler/bin/.ready\nelse\n  python3 scripts/ci_fetch_github_artifact.py --run-id "${{ github.run_id }}" \\\n    --name verity-compiler-binaries --out compiler/bin\nfi'},
                                         {'name': 'Download compiler binaries',
                                          'if': "steps.local-restore-compiler-binaries.outcome != 'success'",
                                          'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                          'with': {'name': 'verity-compiler-binaries',
                                                   'path': 'compiler/bin'}},
                                         {'name': 'Setup Foundry environment',
                                          'uses': './.github/actions/setup-foundry'}],
                             'foundry-patched': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                                  'with': {'submodules': 'recursive'}},
                                                 {'name': 'Restore prepared Lean workspace build (local)',
                                                  'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-build \\\n  --timeout 60'},
                                                 {'name': 'Download prepared Lean workspace build',
                                                  'if': "steps.local-restore-lean-workspace.outcome != 'success'",
                                                  'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                                  'with': {'name': 'lean-workspace-build'}},
                                                 {'name': 'Restore compiler workspace build (local)',
                                                  'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-compiler-build \\\n  --timeout 60'},
                                                 {'name': 'Download compiler workspace build',
                                                  'if': "steps.local-restore-compiler-workspace.outcome != 'success'",
                                                  'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                                  'with': {'name': 'lean-workspace-compiler-build'}},
                                                 {'name': 'Setup Foundry environment',
                                                  'uses': './.github/actions/setup-foundry',
                                                  'with': {'yul-artifact-name': 'generated-yul-patched',
                                                           'yul-artifact-path': 'compiler/yul-patched'}}],
                             'foundry-multi-seed': [{'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
                                                     'with': {'submodules': 'recursive'}},
                                                    {'name': 'Restore compiler binaries (local)',
                                                     'run': 'source_dir="${VERIFY_LOCAL_ARTIFACT_ROOT}/${{ github.run_id }}/verity-compiler-binaries"\nif [ -f "$source_dir/.ready" ]; then\n  mkdir -p compiler/bin\n  cp -a "$source_dir/." compiler/bin/\n  rm -f compiler/bin/.ready\nelse\n  python3 scripts/ci_fetch_github_artifact.py --run-id "${{ github.run_id }}" \\\n    --name verity-compiler-binaries --out compiler/bin\nfi'},
                                                    {'name': 'Download compiler binaries',
                                                     'if': "steps.local-restore-compiler-binaries.outcome != 'success'",
                                                     'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131',
                                                     'with': {'name': 'verity-compiler-binaries',
                                                              'path': 'compiler/bin'}},
                                                    {'name': 'Setup Foundry environment',
                                                     'uses': './.github/actions/setup-foundry'}],
                             'failure-hints': [{'name': 'Post CI failure hints',
                                                'uses': 'actions/github-script@f28e40c7f34bde8b3046d885e986cb6290c5673b',
                                                'env': {'NEEDS_JSON': '${{ toJson(needs) }}'},
                                                'with': {'script': 'const marker = "<!-- '
                                                                   'ci-failure-hints -->";\n'
                                                                   'const needs = '
                                                                   'JSON.parse(process.env.NEEDS_JSON '
                                                                   '|| "{}");\n'
                                                                   'const failed = '
                                                                   'Object.entries(needs)\n'
                                                                   '  .filter(([, info]) => info '
                                                                   '&& info.result === "failure")\n'
                                                                   '  .map(([name]) => name);\n'
                                                                   'if (failed.length === 0) {\n'
                                                                   '  core.info("No failed jobs; '
                                                                   'no hint comment needed.");\n'
                                                                   '  return;\n'
                                                                   '}\n'
                                                                   '\n'
                                                                   'const lines = [];\n'
                                                                   'lines.push(marker);\n'
                                                                   'lines.push("### CI Failure '
                                                                   'Hints");\n'
                                                                   'lines.push("");\n'
                                                                   'lines.push("Failed jobs: " + '
                                                                   'failed.map((n) => "`" + n + '
                                                                   '"`").join(", "));\n'
                                                                   'lines.push("");\n'
                                                                   'lines.push("Copy-paste local '
                                                                   'triage:");\n'
                                                                   'lines.push("```bash");\n'
                                                                   'lines.push("make check");\n'
                                                                   'lines.push("lake build");\n'
                                                                   'lines.push("FOUNDRY_PROFILE=difftest '
                                                                   'forge test -vv");\n'
                                                                   'lines.push("```");\n'
                                                                   'const body = '
                                                                   'lines.join("\\n");\n'
                                                                   '\n'
                                                                   'const owner = '
                                                                   'context.repo.owner;\n'
                                                                   'const repo = '
                                                                   'context.repo.repo;\n'
                                                                   'const issue_number = '
                                                                   'context.issue.number;\n'
                                                                   'const comments = await '
                                                                   'github.paginate(github.rest.issues.listComments, '
                                                                   '{\n'
                                                                   '  owner,\n'
                                                                   '  repo,\n'
                                                                   '  issue_number,\n'
                                                                   '  per_page: 100\n'
                                                                   '});\n'
                                                                   'const existing = '
                                                                   'comments.find((c) =>\n'
                                                                   '  c.user && c.user.type === '
                                                                   '"Bot" && typeof c.body === '
                                                                   '"string" && '
                                                                   'c.body.includes(marker)\n'
                                                                   ');\n'
                                                                   'if (existing) {\n'
                                                                   '  await '
                                                                   'github.rest.issues.updateComment({\n'
                                                                   '    owner,\n'
                                                                   '    repo,\n'
                                                                   '    comment_id: existing.id,\n'
                                                                   '    body\n'
                                                                   '  });\n'
                                                                   '} else {\n'
                                                                   '  await '
                                                                   'github.rest.issues.createComment({\n'
                                                                   '    owner,\n'
                                                                   '    repo,\n'
                                                                   '    issue_number,\n'
                                                                   '    body\n'
                                                                   '  });\n'
                                                                   '}'}}]},
 'expected_checks_commands': ['make check'],
 'required_makefile_check_commands': ['python3 scripts/property_pipeline.py check',
                                      'python3 scripts/lean_lint.py --only contract_structure',
                                      'python3 scripts/lean_lint.py --only paths',
                                      'python3 scripts/lean_lint.py --only compilationmodel_split',
                                      'python3 scripts/lean_lint.py --only axioms',
                                      'python3 scripts/lean_lint.py --only trust_surface_registry',
                                      'python3 scripts/check_benchmark_cases.py',
                                      'python3 scripts/check_verification_status_doc.py',
                                      'python3 scripts/generate_verify_sync_spec.py --check',
                                      'python3 scripts/check_verify_sync.py',
                                      'python3 scripts/check_bridge_coverage_sync.py',
                                      'python3 scripts/check_builtin_bridge_matrix_sync.py',
                                      'python3 scripts/docsync.py --check --only '
                                      'interpreter_feature_boundary_catalog',
                                      'python3 scripts/check_interpreter_feature_summary_sync.py',
                                      'python3 scripts/docsync.py --check --only '
                                      'low_level_call_boundary',
                                      'python3 scripts/docsync.py --check --only '
                                      'linear_memory_boundary',
                                      'python3 scripts/docsync.py --check --only '
                                      'axiomatized_primitive_boundary',
                                      'python3 scripts/docsync.py --check --only '
                                      'struct_mapping_surface',
                                      'python3 scripts/docsync.py --check --only layer2_boundary',
                                      'python3 scripts/docsync.py --check --only '
                                      'layer2_boundary_catalog',
                                      'python3 scripts/check_issue_templates.py',
                                      'python3 scripts/check_docs_workflow_sync.py',
                                      'python3 scripts/check_solc_pin.py',
                                      'python3 scripts/check_macro_health.py',
                                      'python3 scripts/lean_lint.py --only storage_layout',
                                      'python3 scripts/lean_lint.py --only lean_hygiene',
                                      'python3 scripts/check_gas.py coverage',
                                      'python3 scripts/check_compiler_boundaries.py',
                                      'python3 scripts/check_importer_name_selection.py',
                                      'python3 scripts/check_lake_default_coverage.py',
                                      'python3 scripts/lean_lint.py --only '
                                      'split_compiler_test_artifacts',
                                      'python3 scripts/check_yul.py --builtin-boundary-only',
                                      'python3 scripts/lean_lint.py --only rewrite_proof_metadata',
                                      'python3 scripts/generate_evmyullean_capability_report.py '
                                      '--check',
                                      'python3 scripts/generate_evmyullean_native_lowering_report.py '
                                      '--check',
                                      'python3 scripts/generate_print_axioms.py',
                                      'python3 scripts/generate_print_axioms.py --check',
                                      'python3 scripts/generate_trust_surface_report.py',
                                      'python3 scripts/generate_trust_surface_report.py --check',
                                      'python3 scripts/lean_lint.py --only proof_length',
                                      'python3 scripts/check_issue_1060_integrity.py',
                                      "python3 -m unittest discover -s scripts -p 'test_*.py' -v"],
 'expected_checks_other_commands': [],
 'expected_build_commands': ['check_lean_warning_regression.py --log lake-build.log',
                             'setup_solc_import.py',
                             'generate_print_axioms.py',
                             'solidity_import_mutations.py'],
 'required_build_run_commands': ['lake build PrintAxioms', 'lake build SolidityImportSmoke'],
 'expected_build_audit_commands': ['check_split_package_builds.py',
                                   'check_axioms.py',
                                   'generate_print_axioms.py',
                                   'check_proof_length.py --format=markdown >> '
                                   '$GITHUB_STEP_SUMMARY',
                                   'report_property_coverage.py --format=markdown >> '
                                   '$GITHUB_STEP_SUMMARY',
                                   'check_storage_layout.py --format=markdown >> '
                                   '$GITHUB_STEP_SUMMARY'],
 'required_build_audit_run_commands': ['lake build PrintAxioms', 'lake env lean PrintAxioms.lean'],
 'expected_build_compiler_commands': [],
 'required_build_compiler_run_commands': ['verity-compiler',
                                          'difftest-interpreter',
                                          'gas-report',
                                          '--output compiler/yul',
                                          '--output compiler/yul-patched',
                                          'lake exe gas-report --manifest '
                                          'packages/verity-examples/contracts.manifest > '
                                          'gas-report-static.tsv',
                                          'lake exe gas-report --manifest '
                                          'packages/verity-examples/contracts.manifest '
                                          '--enable-patches --patch-max-iterations 2 > '
                                          'gas-report-static-patched.tsv'],
 'expected_compiler_audit_commands': ['ci_fetch_github_artifact.py --run-id "${{ github.run_id }}" '
                                      '--name verity-compiler-binaries --out compiler/bin',
                                      'check_gas.py coverage --dir compiler/yul --dir '
                                      'compiler/yul-patched',
                                      'keccak256.py --self-test',
                                      'check_selectors.py --check-fixtures',
                                      'check_yul.py --dir compiler/yul --dir compiler/yul-patched '
                                      '--require-same-files compiler/yul compiler/yul-patched',
                                      'check_gas.py report',
                                      'check_patch_gas_delta.py --baseline-report '
                                      'gas-report-static.tsv --patched-report '
                                      'gas-report-static-patched.tsv --min-improved-contracts 0 '
                                      '--summary-markdown patch-gas-delta-summary.md >> '
                                      '"$GITHUB_STEP_SUMMARY"'],
 'required_compiler_audit_run_commands': ['lake build EvmYul'],
 'expected_foundry': {'shards': 4, 'seed': 42},
 'expected_foundry_patched': {'seed': 42,
                              'shard_count': 1,
                              'shard_index': 0,
                              'no_match_test': 'Random10000'},
 'expected_foundry_multi_seed': {'seeds': [0, 1, 42, 123, 999, 12345, 67890],
                                 'no_match_test': 'Random10000'},
 'expected_foundry_gas_calibration': {'profile': 'difftest',
                                      'artifact': 'static-gas-report',
                                      'command': 'python3 scripts/check_gas.py calibration '
                                                 '--static-report gas-report-static.tsv'},
 'expected_uploaded_artifacts': {'build': ['lean-workspace-build'],
                                 'build-audits': ['axiom-dependency-report'],
                                 'build-compiler-binaries': ['difftest-interpreter',
                                                             'verity-compiler-binaries',
                                                             'lean-workspace-compiler-build',
                                                             'generated-yul',
                                                             'generated-yul-patched',
                                                             'patch-coverage-report',
                                                             'static-gas-report',
                                                             'static-gas-report-patched'],
                                 'lean-profile': ['lean-perf-queue']},
 'expected_uploaded_artifact_paths': {'build': ['lean-workspace-build.tar.zst'],
                                      'build-audits': ['axiom-report.md\naxiom-report-raw.log'],
                                      'build-compiler-binaries': ['.lake/build/bin/difftest-interpreter',
                                                                  'compiler/bin',
                                                                  'lean-workspace-compiler-build.tar.zst',
                                                                  'compiler/yul',
                                                                  'compiler/yul-patched',
                                                                  'compiler/patch-report.tsv',
                                                                  'gas-report-static.tsv',
                                                                  'gas-report-static-patched.tsv'],
                                      'lean-profile': ['lean-perf-queue.md']},
 'expected_downloaded_artifacts': {'build-audits': ['lean-workspace-build'],
                                   'build-compiler-binaries': ['lean-workspace-build'],
                                   'compiler-audits': ['lean-workspace-build',
                                                       'lean-workspace-compiler-build',
                                                       'generated-yul',
                                                       'generated-yul-patched',
                                                       'static-gas-report',
                                                       'static-gas-report-patched',
                                                       'patch-coverage-report',
                                                       'verity-compiler-binaries'],
                                   'compiler-regressions': ['lean-workspace-build',
                                                            'lean-workspace-compiler-build'],
                                   'foundry-gas-calibration': ['static-gas-report'],
                                   'foundry-patched': ['lean-workspace-build',
                                                       'lean-workspace-compiler-build']},
 'expected_downloaded_artifact_paths': {'build-audits': [None],
                                        'build-compiler-binaries': [None],
                                        'compiler-audits': [None,
                                                            None,
                                                            'compiler/yul',
                                                            'compiler/yul-patched',
                                                            None,
                                                            None,
                                                            'compiler',
                                                            'compiler/bin'],
                                        'compiler-regressions': [None,
                                                                 None],
                                        'foundry-gas-calibration': [None],
                                         'foundry-patched': [None,
                                                             None]}}

SPEC['expected_jobs'] = [
    'closed-pr-cleanup',
    'changes',
    'checks',
    'timeout-watchdog',
    'build',
    'build-audits',
    'build-compiler-binaries',
    'compiler-audits',
    'compiler-regressions',
    'lean-profile',
    'foundry-gas-calibration',
    'foundry',
    'foundry-patched',
    'foundry-multi-seed',
    'failure-hints',
]

SPEC['expected_job_needs'] = {
    'closed-pr-cleanup': [],
    'changes': [],
    'checks': ['changes'],
    'timeout-watchdog': ['checks'],
    'build': ['changes'],
    'build-audits': ['changes', 'checks', 'build'],
    'build-compiler-binaries': ['changes', 'checks', 'build'],
    'compiler-audits': ['changes', 'checks', 'build', 'build-compiler-binaries'],
    'compiler-regressions': ['changes', 'checks', 'build', 'build-compiler-binaries'],
    'lean-profile': ['changes', 'build'],
    'foundry-gas-calibration': ['changes', 'build-compiler-binaries'],
    'foundry': ['changes', 'build-compiler-binaries'],
    'foundry-patched': ['changes', 'build-compiler-binaries'],
    'foundry-multi-seed': ['changes', 'build-compiler-binaries'],
    'failure-hints': ['checks', 'build', 'build-audits', 'build-compiler-binaries', 'compiler-audits', 'compiler-regressions', 'foundry-gas-calibration', 'foundry', 'foundry-patched', 'foundry-multi-seed'],
}

SPEC['expected_job_if_conditions'].update({
    'build-compiler-binaries': "needs.checks.result == 'success' && needs.build.result == 'success' && needs.changes.outputs.compiler == 'true'",
})

SPEC['expected_job_runs_on'].update({
    'build-compiler-binaries': 'lean-auto-max8c-max16g-ubuntu-2604',
})

SPEC['expected_job_timeouts'].update({
    'build-compiler-binaries': 360,
})

SPEC['build_compiler_job_names'] = [
    'build-compiler-binaries',
]

SPEC['expected_step_contracts']['build-compiler-binaries'] = [
    {'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803', 'with': {'submodules': 'recursive'}},
    {'name': 'Restore compiler ccache fallback cache',
     'if': "env.VERIFY_CLEAN_BUILD != 'true'",
     'uses': 'actions/cache/restore@caa296126883cff596d87d8935842f9db880ef25',
     'with': {'path': '${{ runner.temp }}/compiler-ccache-cache',
              'key': "compiler-ccache-cache-${{ env.VERIFY_CACHE_BUCKET }}-${{ runner.os }}-${{ hashFiles('lean-toolchain') }}-${{ hashFiles('lakefile.lean') }}-${{ hashFiles('lake-manifest.json') }}-${{ github.run_id }}"}},
    {'name': 'Restore prepared Lean workspace build (local)', 'env': {'TURBO_LEAN': '${{ steps.turbo-lean.outputs.binary }}'}, 'run': 'scripts/ci_local_persistence.sh fetch \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-build \\\n  --timeout 60'},
    {'name': 'Download prepared Lean workspace build', 'if': "steps.local-restore-lean-workspace.outcome != 'success'", 'uses': 'actions/download-artifact@37930b1c2abaa49bbe596cd826c3c89aef350131', 'with': {'name': 'lean-workspace-build'}},
    {'name': 'Build verity-compiler', 'uses': './.github/actions/build-compiler-target'},
    {'name': "Restore Mathlib's generated C files",
     'run': '''# `get!` writes this file with the others; the cones never hold it.
if [ -f .lake/packages/mathlib/.lake/build/ir/Mathlib/Init.c ]; then
  echo "Mathlib's generated C files are already present"
  exit 0
fi
for attempt in 1 2; do
  if timeout -k 10 600 lake exe cache get! Contracts.Interpreter; then
    exit 0
  fi
  echo "::warning::lake exe cache get! failed (attempt ${attempt} of 2)"
done
echo "::warning::Mathlib's cache is unavailable; Lake builds the missing modules from source"'''},
    {'name': 'Build difftest-interpreter', 'uses': './.github/actions/build-compiler-target'},
    {'name': 'Build gas-report', 'uses': './.github/actions/build-compiler-target'},
    # The save must use the restore step's path: the path is part of a cache entry's identity.
    {'name': 'Save compiler ccache fallback cache',
     'if': "always() && steps.stage-ccache.outputs.staged == 'true'",
     'uses': 'actions/cache/save@caa296126883cff596d87d8935842f9db880ef25',
     'with': {'path': '${{ runner.temp }}/compiler-ccache-cache',
              'key': "compiler-ccache-cache-${{ env.VERIFY_CACHE_BUCKET }}-${{ runner.os }}-${{ hashFiles('lean-toolchain') }}-${{ hashFiles('lakefile.lean') }}-${{ hashFiles('lake-manifest.json') }}-${{ github.run_id }}"}},
    {'name': 'Upload difftest interpreter', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'difftest-interpreter', 'path': '.lake/build/bin/difftest-interpreter'}},
    {'name': 'Upload compiler binaries', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'verity-compiler-binaries', 'path': 'compiler/bin', 'compression-level': '0'}},
    {'name': 'Upload compiler workspace build', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'lean-workspace-compiler-build', 'path': 'lean-workspace-compiler-build.tar.zst', 'compression-level': '0'}},
    {'name': 'Upload generated Yul', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'generated-yul', 'path': 'compiler/yul'}},
    {'name': 'Upload patched Yul', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'generated-yul-patched', 'path': 'compiler/yul-patched'}},
    {'name': 'Upload smoke Yul', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'generated-yul-smoke', 'path': 'compiler/yul-smoke'}},
    {'name': 'Upload patched smoke Yul', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'generated-yul-patched-smoke', 'path': 'compiler/yul-patched-smoke'}},
    {'name': 'Upload patch coverage report', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'patch-coverage-report', 'path': 'compiler/patch-report.tsv'}},
    {'name': 'Upload static gas report', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'static-gas-report', 'path': 'gas-report-static.tsv'}},
    {'name': 'Upload patched static gas report', 'uses': 'actions/upload-artifact@043fb46d1a93c77aae656e7c1c64a875d1fc6a0a', 'with': {'name': 'static-gas-report-patched', 'path': 'gas-report-static-patched.tsv'}},
]

SPEC['expected_uploaded_artifacts'] = {
    'build': ['lean-workspace-build'],
    'build-audits': ['axiom-dependency-report'],
    'build-compiler-binaries': ['difftest-interpreter', 'verity-compiler-binaries', 'lean-workspace-compiler-build',
                                'generated-yul', 'generated-yul-patched',
                                'generated-yul-smoke', 'generated-yul-patched-smoke',
                                'patch-coverage-report',
                                'static-gas-report', 'static-gas-report-patched'],
    'lean-profile': ['lean-perf-queue'],
}

SPEC['expected_uploaded_artifact_paths'] = {
    'build': ['lean-workspace-build.tar.zst'],
    'build-audits': ['axiom-report.md\naxiom-report-raw.log'],
    'build-compiler-binaries': ['.lake/build/bin/difftest-interpreter', 'compiler/bin', 'lean-workspace-compiler-build.tar.zst',
                                'compiler/yul', 'compiler/yul-patched',
                                'compiler/yul-smoke', 'compiler/yul-patched-smoke',
                                'compiler/patch-report.tsv',
                                'gas-report-static.tsv', 'gas-report-static-patched.tsv'],
    'lean-profile': ['lean-perf-queue.md'],
}

SPEC['expected_downloaded_artifacts'] = {
    'build-audits': ['lean-workspace-build'],
    'build-compiler-binaries': ['lean-workspace-build'],
    'compiler-audits': ['lean-workspace-build', 'lean-workspace-compiler-build', 'generated-yul', 'generated-yul-patched', 'static-gas-report', 'static-gas-report-patched', 'patch-coverage-report', 'verity-compiler-binaries'],
    'compiler-regressions': ['lean-workspace-build', 'lean-workspace-compiler-build'],
    'foundry-gas-calibration': ['static-gas-report'],
    'foundry': ['verity-compiler-binaries', 'generated-yul-smoke'],
    'foundry-patched': ['lean-workspace-build', 'lean-workspace-compiler-build', 'generated-yul-patched-smoke'],
    'foundry-multi-seed': ['verity-compiler-binaries', 'generated-yul-smoke'],
}

SPEC['expected_downloaded_artifact_paths'] = {
    'build-audits': [None],
    'build-compiler-binaries': [None],
    'compiler-audits': [None, None, 'compiler/yul', 'compiler/yul-patched', None, None, 'compiler', 'compiler/bin'],
    'compiler-regressions': [None, None],
    'foundry-gas-calibration': [None],
    'foundry': ['compiler/bin', 'compiler/yul-smoke'],
    'foundry-patched': [None, None, 'compiler/yul-patched-smoke'],
    'foundry-multi-seed': ['compiler/bin', 'compiler/yul-smoke'],
}


def build_spec() -> dict:
    return copy.deepcopy(SPEC)

# Solidity slice differential changes require the compiled-model validation lane.
for _lane in ("build_paths", "compiler_paths"):
    SPEC[_lane][SPEC[_lane].index("lean-toolchain"):SPEC[_lane].index("lean-toolchain")] = ['scripts/solidity_differential/**', 'scripts/solidity_import_differential.py', 'scripts/check_solidity_differential.sh', 'scripts/solidity_import_mutations.py', 'scripts/test_solidity_stateful*.py', 'scripts/setup_solc_import.py', 'scripts/solidity_import_coverage.py', 'scripts/solidity_import_corpus/**']
SPEC["expected_uploaded_artifacts"]["compiler-regressions"] = ["solidity-import-differential-${{ matrix.shard }}"]
SPEC["expected_uploaded_artifact_paths"]["compiler-regressions"] = [".lake/import-differential/**\n.lake/stateful-*/**\n.lake/denote-rejections-*/**\n!.lake/import-differential/**/.lake/build/**\n!.lake/import-differential/**/.lake/packages/**"]
for _key in ("expected_uploaded_artifacts", "expected_uploaded_artifact_paths"):
    _profile = SPEC[_key].pop("lean-profile")
    SPEC[_key]["lean-profile"] = _profile

# Importer/Denote mutation campaigns: ~180 isolated snapshots, each recompiling
# Compiler.SolidityImport.Import, sharded off the proof `build` job.
SPEC['expected_jobs'].insert(SPEC['expected_jobs'].index('build-audits') + 1, 'import-mutations')
SPEC['medium_runner_jobs'].insert(1, 'import-mutations')
SPEC['expected_job_needs']['import-mutations'] = ['changes', 'checks', 'build']
SPEC['expected_job_needs']['failure-hints'].insert(
    SPEC['expected_job_needs']['failure-hints'].index('build-audits') + 1, 'import-mutations')
SPEC['expected_job_if_conditions']['import-mutations'] = (
    "needs.checks.result == 'success' && needs.build.result == 'success' && "
    "needs.changes.outputs.build == 'true' && (github.event_name == 'schedule' || "
    "github.event_name == 'workflow_dispatch' || "
    "contains(github.event.pull_request.labels.*.name, 'ci:mutations'))")
SPEC['expected_job_runs_on']['import-mutations'] = 'lean-8vcpu-ubuntu-2604'
SPEC['expected_job_timeouts']['import-mutations'] = 300
SPEC['expected_job_strategy_fail_fast']['import-mutations'] = False
SPEC['expected_build_commands'].remove('solidity_import_mutations.py')
SPEC['expected_downloaded_artifacts'] = {
    'build-audits': SPEC['expected_downloaded_artifacts']['build-audits'],
    'import-mutations': ['lean-workspace-build'],
    **{k: v for k, v in SPEC['expected_downloaded_artifacts'].items() if k != 'build-audits'},
}
SPEC['expected_downloaded_artifact_paths'] = {
    'build-audits': SPEC['expected_downloaded_artifact_paths']['build-audits'],
    'import-mutations': [None],
    **{k: v for k, v in SPEC['expected_downloaded_artifact_paths'].items() if k != 'build-audits'},
}

# Tiered pipeline: compiler-regressions (~2 runner-hours) runs on main pushes,
# nightly, dispatch, or PRs labelled ci:full; every stateful check now runs to
# the end (6 wide, slowest ~45 min), so its job timeout is 200 min. foundry shards get 45 min (nippur).
SPEC['expected_job_if_conditions']['compiler-regressions'] = (
    "needs.checks.result == 'success' && needs.build.result == 'success' && "
    "needs.build-compiler-binaries.result == 'success' && needs.changes.outputs.compiler == 'true' && "
    "(github.event_name != 'pull_request' || contains(github.event.pull_request.labels.*.name, 'ci:full'))")
SPEC['expected_job_timeouts']['compiler-regressions'] = 200
SPEC['expected_job_timeouts']['foundry'] = 45

# ci-gate: the single required status check on main.
CI_GATE_NEEDS = ['changes', 'checks', 'build', 'build-audits', 'import-mutations',
                 'importer-differential', 'build-compiler-binaries', 'compiler-audits', 'compiler-regressions',
                 'foundry-gas-calibration', 'foundry', 'foundry-patched', 'foundry-multi-seed']
SPEC['pull_request_unfiltered'] = True
SPEC['expected_jobs'].append('ci-gate')
SPEC['expected_job_needs']['ci-gate'] = CI_GATE_NEEDS
SPEC['expected_job_if_conditions']['ci-gate'] = (
    "always() && !(github.event_name == 'pull_request' && github.event.action == 'closed')")
SPEC['expected_job_runs_on']['ci-gate'] = 'ubuntu-latest'
SPEC['expected_job_timeouts']['ci-gate'] = 5
SPEC['expected_job_permissions']['ci-gate'] = {'contents': 'read'}

# Importer-only PRs skip the compiler/Foundry lane (no compiler executable imports
# Compiler.SolidityImport) and run the importer slice comparisons here instead.
SPEC['expected_jobs'].insert(SPEC['expected_jobs'].index('import-mutations') + 1, 'importer-differential')
SPEC['medium_runner_jobs'].insert(SPEC['medium_runner_jobs'].index('import-mutations') + 1, 'importer-differential')
SPEC['expected_job_needs']['importer-differential'] = ['changes', 'checks', 'build']
SPEC['expected_job_needs']['failure-hints'].insert(
    SPEC['expected_job_needs']['failure-hints'].index('import-mutations') + 1, 'importer-differential')
SPEC['expected_job_if_conditions']['importer-differential'] = (
    "needs.checks.result == 'success' && needs.build.result == 'success' && "
    "needs.changes.outputs.importer == 'true'")
SPEC['expected_job_runs_on']['importer-differential'] = 'lean-16vcpu-ubuntu-2604'
SPEC['expected_job_timeouts']['importer-differential'] = 45
SPEC['expected_job_outputs']['changes']['importer'] = '${{ steps.effective.outputs.importer }}'

_eff = next(st for st in SPEC['expected_step_contracts']['changes'] if st.get('id') == 'effective')
_eff['env'] = {'FORCE_FULL_RUN': '${{ env.VERIFY_FORCE_FULL_RUN }}', 'CODE_CHANGED': '${{ steps.filter.outputs.code }}', 'BUILD_CHANGED': '${{ steps.filter.outputs.build }}', 'COMPILER_CHANGED': '${{ steps.filter.outputs.compiler }}', 'CHANGED_FILES': '${{ steps.filter.outputs.changed_files }}', 'IMPORTER_CHANGED': '${{ steps.filter.outputs.importer }}', 'EVENT_NAME': '${{ github.event_name }}', 'FULL_TIER': "${{ github.event_name != 'pull_request' || contains(github.event.pull_request.labels.*.name, 'ci:full') }}"}
_eff['run'] = '# FULL_TIER uses the same tier test as compiler-regressions: main pushes,\n# nightly, dispatch and ci:full PRs.\n# `compiler` is decided per changed file here, not by the paths-filter\n# output: with the default `some` quantifier a `!Verity/Proofs/**` entry\n# matches every file outside Verity/Proofs, so any change (docs too) used\n# to count as a compiler change. The list below is the filter\'s intent.\n# Importer paths are excluded: the compiler executables, Contracts and the\n# Foundry suites never import Compiler.SolidityImport (checked against\n# their Lake import cones), and `importer-differential` covers them.\n# A lakefile.lean change counts as importer-only when every changed line\n# names a SolidityImportSmoke target (pull requests only; pushes stay strict).\n# On the full tier an importer change still counts as a compiler change, so\n# compiler-regressions (stateful checks) keeps running there.\nlakefile_only_smoke() {\n  [ "$EVENT_NAME" = "pull_request" ] || return 1\n  git rev-parse --verify -q HEAD^1 >/dev/null || return 1\n  ! git diff HEAD^1 HEAD -- lakefile.lean \\\n    | grep -E \'^[+-]\' | grep -vE \'^(\\+\\+\\+|---)\' \\\n    | grep -vE \'SolidityImportSmoke|^[+-][[:space:]]*$\' | grep -q .\n}\nis_compiler_path() {\n  case "$1" in\n    # Proof directories are not excluded: difftest-interpreter and\n    # compiler-main-test import executable code under */Proofs/**\n    # (e.g. Compiler/Proofs/MappingSlot.lean via Contracts/Common.lean).\n    Compiler/SolidityImport/*|Contracts/SolidityImportSmoke/*) return 1 ;;\n    .github/actions/*|.github/workflows/verify.yml) return 0 ;;\n    Verity/*|Compiler/*|Compiler.lean|Contracts/*|Contracts.lean|examples/*|packages/*|test/*) return 0 ;;\n    lake-manifest.json|lean-toolchain|foundry.toml|foundry.lock|.gitmodules|lib/*) return 0 ;;\n    scripts/check_gas.py|scripts/check_patch_gas_delta.py|scripts/check_selectors.py|scripts/check_yul.py) return 0 ;;\n    scripts/keccak256.py|scripts/lean_cc_ccache_clang.sh|scripts/property_utils.py) return 0 ;;\n    lakefile.lean) lakefile_only_smoke && return 1; return 0 ;;\n  esac\n  return 1\n}\ncompiler_needed=false\neval "set -- $CHANGED_FILES"\nfor f in "$@"; do\n  if is_compiler_path "$f"; then\n    echo "compiler path changed: $f"\n    compiler_needed=true\n    break\n  fi\ndone\nif [ "$FULL_TIER" = "true" ] && [ "$IMPORTER_CHANGED" = "true" ]; then\n  echo "importer change on the full tier: running the compiler jobs"\n  compiler_needed=true\nfi\n\nif [ "$FORCE_FULL_RUN" = "true" ]; then\n  code=true\n  build=true\n  compiler=true\nelse\n  code="$CODE_CHANGED"\n  build="$BUILD_CHANGED"\n  compiler="$compiler_needed"\nfi\n# compiler-regressions already runs the same slice comparisons on the full tier.\nimporter="$IMPORTER_CHANGED"\nif [ "$FORCE_FULL_RUN" = "true" ] || [ "$FULL_TIER" = "true" ]; then importer=false; fi\n\n{\n  echo "code=$code"\n  echo "build=$build"\n  echo "compiler=$compiler"\n  echo "importer=$importer"\n} >> "$GITHUB_OUTPUT"'

def _insert_after(mapping, after, key, value):
    out = {}
    for k, v in mapping.items():
        out[k] = v
        if k == after:
            out[key] = value
    return out

def _insert_before(mapping, before, key, value):
    out = {}
    for k, v in mapping.items():
        if k == before:
            out[key] = value
        out[k] = v
    return out

SPEC['expected_uploaded_artifacts'] = _insert_before(
    SPEC['expected_uploaded_artifacts'], 'build-compiler-binaries', 'importer-differential',
    ['solidity-import-differential-pr'])
SPEC['expected_uploaded_artifact_paths'] = _insert_before(
    SPEC['expected_uploaded_artifact_paths'], 'build-compiler-binaries', 'importer-differential',
    ['.lake/import-differential/**'])
SPEC['expected_downloaded_artifacts'] = _insert_after(
    SPEC['expected_downloaded_artifacts'], 'import-mutations', 'importer-differential',
    ['lean-workspace-build'])
SPEC['expected_downloaded_artifact_paths'] = _insert_after(
    SPEC['expected_downloaded_artifact_paths'], 'import-mutations', 'importer-differential', [None])

# Runner routers: `route-build` (after `build`) and `route-compiler` (after
# `build-compiler-binaries`) run scripts/ci_route_pools.py on ubuntu-latest right
# before their job groups fan out, and pick build-medium while it has free slots
# for the group, else lean-8vcpu. ROUTED_RUNS_ON[job] is the only runs-on a
# routed job may use, and the job must need the router it names.
ROUTERS = {
    'route-build': ('build', 'after build',
                    [('build-audits', '1'), ('importer-differential', '1'),
                     ('import-mutations', '24')]),
    'route-compiler': ('build-compiler-binaries', 'after build-compiler-binaries',
                       [('compiler-audits', '1'), ('foundry-gas-calibration', '1'),
                        ('foundry', '4/2'), ('foundry-patched', '1'),
                        ('foundry-multi-seed', '7/1')]),
}
ROUTER_OF = {job: router for router, (_, _, groups) in ROUTERS.items() for job, _ in groups}


def _route_output(job, field):
    return f"needs.{ROUTER_OF[job]}.outputs.{job.replace('-', '_')}_{field}"


ROUTED_RUNS_ON = {job: '${{ fromJSON(' + _route_output(job, 'runs_on') + ') }}'
                  for job in ROUTER_OF}
ROUTED_RUNNER_JOBS = list(ROUTER_OF)
SPEC['routed_runs_on'] = dict(ROUTED_RUNS_ON)
SPEC['routed_runner_jobs'] = list(ROUTED_RUNNER_JOBS)
SPEC['expected_workflow_env']['VERIFY_ROUTE_POOLS_DEFAULT'] = (
    '[{"name":"build-medium","labels":["self-hosted","linux","x64","verity","build","build-medium"],'
    '"slots":3},{"name":"lean-8","labels":["lean-auto-max16c-max24g-ubuntu-2604"]}]')
for _router, (_after, _title, _groups) in ROUTERS.items():
    _first = _groups[0][0]
    SPEC['expected_jobs'].insert(SPEC['expected_jobs'].index(_first), _router)
    SPEC['expected_job_needs'] = _insert_before(SPEC['expected_job_needs'], _first, _router, [_after])
    SPEC['expected_job_runs_on'] = _insert_before(
        SPEC['expected_job_runs_on'], _first, _router, 'ubuntu-latest')
    SPEC['expected_job_timeouts'] = _insert_before(SPEC['expected_job_timeouts'], _first, _router, 5)
    SPEC['expected_job_permissions'] = _insert_before(
        SPEC['expected_job_permissions'], 'failure-hints',
        _router, {'actions': 'read', 'contents': 'read'})
    SPEC['expected_job_outputs'][_router] = {
        f"{job.replace('-', '_')}_{field}":
            '${{ steps.route.outputs.' + f"{job.replace('-', '_')}_{field}" + ' }}'
        for job, _ in _groups for field in ('runs_on', 'on_lean')
    }
    SPEC['expected_step_contracts'][_router] = [
        {'uses': 'actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803',
         'with': {'persist-credentials': 'false', 'sparse-checkout-cone-mode': 'false'}},
        {'id': 'route', 'name': 'Choose runner pools',
         'env': {'GH_TOKEN': '${{ github.token }}', 'REPO': '${{ github.repository }}',
                 'RUNNER_ROUTE': "${{ inputs.runner_route || 'auto' }}",
                 'ROUTE_POOLS': '${{ vars.ROUTE_POOLS }}'},
         'run': f'python3 scripts/ci_route_pools.py --title "{_title}" \\\n'
                + ' \\\n'.join(f'  --group {job}={count}' for job, count in _groups)},
    ]
for _job in ROUTED_RUNNER_JOBS:
    SPEC['expected_job_needs'][_job].insert(1, ROUTER_OF[_job])
    SPEC['expected_job_runs_on'][_job] = ROUTED_RUNS_ON[_job]
SPEC['expected_job_needs']['ci-gate'][1:1] = list(ROUTERS)
# build-medium keeps main's matrix throttles; lean.ci runs every shard at once.
SPEC['expected_job_strategy_max_parallel']['foundry'] = (
    "${{ " + _route_output('foundry', 'on_lean') + " == 'true' && 4 || 2 }}")
SPEC['expected_job_strategy_max_parallel']['foundry-multi-seed'] = (
    "${{ " + _route_output('foundry-multi-seed', 'on_lean') + " == 'true' && 7 || 1 }}")
for _job in ('build-audits', 'importer-differential'):
    SPEC['expected_step_contracts'].setdefault(_job, []).insert(0, {
        'name': 'Cap Lean threads on build-medium',
        'if': _route_output(_job, 'on_lean') + " != 'true'",
        'run': 'echo "LEAN_NUM_THREADS=4" >> "$GITHUB_ENV"',
    })
# Lake parallelism follows the VM's memory on lean.ci (3 GiB per Lean/clang
# process, clamped to [2, min(vCPUs, 8)]): an 8-vCPU VM with ~11 GiB failed
# with ENOMEM at 8. build-medium keeps its own per-host caps.
for _job in ('build', 'build-compiler-binaries', 'compiler-regressions', 'lean-profile'):
    SPEC['expected_step_contracts'].setdefault(_job, []).append({
        'name': 'Bound Lean threads by VM memory',
        'run': 'scripts/ci_lean_threads.sh',
    })
for _job in ('build-audits', 'importer-differential', 'compiler-audits'):
    SPEC['expected_step_contracts'][_job].append({
        'name': 'Bound Lean threads by VM memory',
        'if': _route_output(_job, 'on_lean') + " == 'true'",
        'run': 'scripts/ci_lean_threads.sh',
    })

# The build job's per-run `.lake` save is the only one: the manifest-only save
# never hit (the build job's primary key is per run) and re-uploaded 2.9 GB.
SPEC['expected_step_contracts']['build'] = [
    st for st in SPEC['expected_step_contracts']['build'] if st.get('name') != 'Save Lake packages cache'
]

# turbo-lean builds every Lean target across `build` (using `--audit` on main pushes
# to mint trusted CAS + dependency cones and fast-local mode on PRs) and downstream
# jobs (`build-audits`, `build-compiler-binaries`, `compiler-regressions`, `import-mutations`).
TURBO_LEAN_REV = 'aada34c465676fd811e829527ced58b33d91865e'
_build_steps = SPEC['expected_step_contracts']['build']
_setup_lean = next(st for st in _build_steps if st.get('name') == 'Setup Lean')
_setup_lean['with']['use-build-sticky-disk'] = 'false'
_setup_lean['with'].pop('build-sticky-disk-key', None)
# turbo-lean's `cache pull --dep-cones` hydrates the external package cones, so
# the build job materializes pinned checkouts from the manifest instead of
# running `lake exe cache get` + `lake update`. The pull step keeps one
# exception, its cold-toolchain bootstrap (pinned below): before the first main
# build on a new Lean toolchain, cas.lean.ci has no cones yet and the step
# falls back to `lake exe cache get` (1 retry) exactly once.
_setup_lean['with']['skip-lake-hydration'] = 'true'
_prebuild = next(st for st in _build_steps if st.get('name') == 'Prebuild shared audit Lean targets')
_prebuild.setdefault('env', {})['SMOKE_CACHE_HIT'] = '${{ steps.restore-smoke.outputs.cache-hit }}'
_prebuild['run'] = """set +e
audit_args=()
if [ "${GITHUB_REF}" = "refs/heads/main" ] && { [ "${GITHUB_EVENT_NAME}" = "push" ] || [ "${GITHUB_EVENT_NAME}" = "workflow_dispatch" ]; }; then
  audit_args=(--audit)
fi
# PRs audit axioms straight from the sources (`turbo-lean audit-axioms`,
# <3s) instead of elaborating the 690-import VerityUnionAxioms module
# (~5m on root edits). Main pushes keep VerityUnionAxioms +
# UnionAxiomsControls, which `build-audits` inspects.
union_axiom_targets=(UnionAxiomsControls VerityUnionAxioms)
axiom_audit_args=()
if [ "${GITHUB_EVENT_NAME}" = "pull_request" ] && "${TURBO_LEAN}" audit-axioms --help >/dev/null 2>&1; then
  # The next step `Run Lean check executables` runs
  # ./.lake/build/bin/audit-controls, which loads
  # UnionAxiomsControls.olean (~1.5s to build): keep it prebuilt.
  # Only VerityUnionAxioms (~5m on root edits) is replaced by
  # `turbo-lean audit-axioms Verity Contracts Compiler`.
  union_axiom_targets=(UnionAxiomsControls VerityUnionAxioms Compiler)
  axiom_audit_args=(audit-axioms Verity Contracts Compiler)
fi
# On a smoke cache hit the restored `Contracts.SolidityImportSmoke` oleans
# match the current inputs; only the library's two `Compiler` roots, which
# the archive does not hold, are left to build.
smoke_lib=(SolidityImportSmoke)
if [ "${SMOKE_CACHE_HIT}" = "true" ]; then
  smoke_lib=(Compiler.SolidityImport.AbiByteLanes Compiler.SolidityImport.AbiMemory)
fi
smoke_targets=()
if [ "${IMPORTER_CHANGED}" = "true" ] || [ "${VERIFY_CLEAN_BUILD}" = "true" ]; then
  smoke_targets=("${smoke_lib[@]}" Compiler.SolidityImport.Differential)
elif [ ! -f .lake/build/lib/lean/Contracts/SolidityImportSmoke/AbiCoverageChecks.olean ] || [ ! -f .lake/build/lib/lean/Compiler/SolidityImport/Differential.olean ]; then
  if [ "${GITHUB_EVENT_NAME}" != "pull_request" ] || [ "${FULL_OR_MUTATIONS_PR}" = "true" ]; then
    smoke_targets=("${smoke_lib[@]}" Compiler.SolidityImport.Differential)
  fi
fi
TURBO_LEAN_JOBS="${LEAN_NUM_THREADS}" "${TURBO_LEAN}" --max-memory-mb "${TURBO_LEAN_MAX_MEMORY_MB}" \\
  build "${audit_args[@]}" AxiomAudit "${union_axiom_targets[@]}" StorageLayoutReport \\
  audit-controls importer-digest-test "${smoke_targets[@]}" \\
  --trust-domain trusted --diagnostics-out lean-audit-diagnostics.jsonl 2>&1 | tee -a lake-build.log
build_status=${PIPESTATUS[0]}
if [ "${build_status}" -ne 0 ]; then
  diagnostics="$(grep -E 'error:|unsolved goals|declaration uses|failed to synthesize|maximum recursion depth' lake-build.log | tail -80)"
  diagnostics="${diagnostics//'%'/'%25'}"
  diagnostics="${diagnostics//$'\\n'/'%0A'}"
  diagnostics="${diagnostics//$'\\r'/'%0D'}"
  echo "::error title=Lean audit target diagnostics::${diagnostics}"
  exit "${build_status}"
fi
if [ "${#axiom_audit_args[@]}" -gt 0 ]; then
  TURBO_LEAN_JOBS="${LEAN_NUM_THREADS}" "${TURBO_LEAN}" --max-memory-mb "${TURBO_LEAN_MAX_MEMORY_MB}" \\
    "${axiom_audit_args[@]}"
fi"""
_build_steps.insert(_build_steps.index(_prebuild) + 1, {
    'name': 'Save SolidityImportSmoke build to cas.lean.ci',
    'if': "(github.event_name == 'push' || github.event_name == 'workflow_dispatch') && github.ref == 'refs/heads/main'",
    'run': 'python3 scripts/solidity_import_smoke_cache.py save',
})
_smoke_restore = {
    'id': 'restore-smoke',
    'name': 'Restore SolidityImportSmoke build from cas.lean.ci',
    'if': "env.VERIFY_CLEAN_BUILD != 'true'",
    'run': 'python3 scripts/solidity_import_smoke_cache.py restore',
}
# The cas.lean.ci pull step owns the cold-toolchain bootstrap: cas.lean.ci
# publishes a toolchain's TLCP v1 dependency cones only after the first main
# build on that toolchain, so the first run after a Lean bump (no dep_cones in
# the pull report, .lake/packages/{proofwidgets,mathlib}/.lake/build still
# empty) falls back to Mathlib's `lake exe cache get` with 1 retry. Every later
# run sees the cones (or a materialized ProofWidgets build) and never invokes
# `lake exe cache get`.
_build_steps.append({
    'name': 'Restore modules and dependency cones from cas.lean.ci',
    'env': {'TURBO_LEAN': '${{ steps.turbo-lean.outputs.binary }}'},
    'run': """set -uo pipefail
if [ "${VERIFY_CLEAN_BUILD}" = "true" ] || [ "${GITHUB_EVENT_NAME}" != "pull_request" ]; then
  rm -rf .lake/build
fi
TURBO_LEAN_HOME="$(mktemp -d "${RUNNER_TEMP}/turbo-lean-XXXXXX")"
echo "TURBO_LEAN_HOME=${TURBO_LEAN_HOME}" >> "$GITHUB_ENV"
export TURBO_LEAN_HOME
# Setup Lean restores .lake, but the dependency cones live in the
# fresh TURBO_LEAN_HOME above. Pull them even on warm PRs so the
# builder can reuse ProofWidgets without running its widgetJsAll target.
git fetch --no-tags --quiet --depth=200 origin "${GITHUB_SHA}" || true
report="${RUNNER_TEMP}/cas-pull.json"
pull_rc=0
"${TURBO_LEAN}" --json cache pull --url https://cas.lean.ci --repo "${GITHUB_REPOSITORY}" \\
  --branch main --project-dir . --trust-domain trusted --dep-cones > "${report}" || pull_rc=$?
echo "cache pull exit ${pull_rc}"
jq -c '{source, matched_commit, ancestor_distance, imported_actions, modules_materialized, dep_cones, elapsed_ms}' "${report}" \\
  | tee -a "$GITHUB_STEP_SUMMARY" || true
# Cold-toolchain bootstrap: cas.lean.ci publishes a toolchain's TLCP
# v1 dependency cones only after the first main build on that
# toolchain, so on the first run after a Lean bump (e.g. v4.37.1) the
# pull above installs no cones and leaves
# .lake/packages/{proofwidgets,mathlib}/.lake/build empty. Run
# Mathlib's `lake exe cache get` exactly once in that case so the
# first main build succeeds and publishes the new toolchain's cones;
# every later run sees the cones (or a materialized ProofWidgets
# build) and never invokes it.
if ! jq -e '(.dep_cones.cones // 0) > 0' "${report}" >/dev/null 2>&1 \\
  && { [ ! -d .lake/packages/proofwidgets/.lake/build ] || [ ! -d .lake/packages/mathlib/.lake/build ]; }; then
  echo "::warning::cas.lean.ci has no dependency cones for $(cat lean-toolchain) yet; running lake exe cache get (cold-toolchain bootstrap)"
  if ! lake exe cache get; then
    echo "::warning::lake exe cache get failed; retrying once"
    sleep 5
    lake exe cache get || echo "::warning::lake exe cache get failed after retry; continuing with source builds"
  fi
else
  echo "cas.lean.ci dependency cones present; skipping lake exe cache get"
fi""",
})
_cas_pull_step = next(
    (i for i, st in enumerate(_build_steps) if st.get('name', '').startswith('Restore modules and dependency cones')),
    len(_build_steps) - 1,
)
_build_steps.insert(_cas_pull_step + 1, _smoke_restore)
_build_steps.insert(_build_steps.index(_prebuild), {
    'name': 'Install turbo-lean',
    'uses': f'lfglabs-dev/turbo-lean/.github/actions/install-cache-client@{TURBO_LEAN_REV}',
})
# Every other pinned install in verify.yml must track the same revision.
for _job in ('build-audits', 'build-compiler-binaries', 'compiler-regressions'):
    SPEC['expected_step_contracts'].setdefault(_job, []).append({
        'id': 'turbo-lean',
        'name': 'Install turbo-lean',
        'uses': f'lfglabs-dev/turbo-lean/.github/actions/install-cache-client@{TURBO_LEAN_REV}',
    })
# ci_local_persistence.sh publish falls back to cas.lean.ci artifact-push,
# which needs the turbo-lean binary: the step exports TURBO_LEAN and the
# job installs turbo-lean (`id: turbo-lean`) before it.
_build_steps.append({
    'name': 'Publish Lean workspace build locally',
    'env': {'TURBO_LEAN': '${{ steps.turbo-lean.outputs.binary }}'},
    'run': 'scripts/ci_local_persistence.sh publish \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-build \\\n  --path lean-workspace-build.tar.zst',
})
# Same for the compiler workspace publish in build-compiler-binaries.
SPEC['expected_step_contracts']['build-compiler-binaries'].append({
    'name': 'Publish compiler workspace build locally',
    'env': {'TURBO_LEAN': '${{ steps.turbo-lean.outputs.binary }}'},
    'run': 'scripts/ci_local_persistence.sh publish \\\n  --run-id "${{ github.run_id }}" \\\n  --name lean-workspace-compiler-build \\\n  --path lean-workspace-compiler-build.tar.zst',
})
SPEC['expected_build_commands'] = [
    'setup_solc_import.py',
    'generate_print_axioms.py',
    'solidity_import_smoke_cache.py restore',
    'check_lean_warning_regression.py --diagnostics lean-diagnostics.jsonl',
    'solidity_import_smoke_cache.py save',
    'generate_storage_layout_report.py --check',
]
SPEC['required_build_run_commands'] = [
    'build "${audit_args[@]}" Verity Contracts',
    'build "${audit_args[@]}" AxiomAudit "${union_axiom_targets[@]}" StorageLayoutReport',
]
SPEC['required_build_audit_run_commands'] = [
    'build PrintAxioms audit-controls importer-digest-test --trust-domain trusted',
    'lean PrintAxioms.lean',
]
SPEC['required_build_compiler_run_commands'] = [
    'verity-compiler',
    'difftest-interpreter',
    'gas-report',
    '--output compiler/yul',
    '--output compiler/yul-patched',
    './.lake/build/bin/gas-report --manifest packages/verity-examples/contracts.manifest > gas-report-static.tsv',
    './.lake/build/bin/gas-report --manifest packages/verity-examples/contracts.manifest --enable-patches --patch-max-iterations 2 > gas-report-static-patched.tsv',
]
SPEC['required_compiler_audit_run_commands'] = ['chmod +x ./.lake/build/bin/gas-report']
# 4-way shard of compiler-regressions: the differential steps run once (shard 0)
# while the stateful campaign is partitioned across the matrix shards.
SPEC['expected_step_contracts']['compiler-regressions'].extend([
    {'name': 'Compare Solidity, Denote and compiled models',
     'if': 'matrix.shard == 0'},
    {'name': 'Stateful Solidity instrument checks',
     'run': '# 46 independent checks; scale concurrency with vCPUs (up to 10 on 16-vCPU VMs).\n'
            'stateful_jobs=$(( $(nproc) / 2 + 2 ))\n'
            '[ "$stateful_jobs" -lt 6 ] && stateful_jobs=6\n'
            '[ "$stateful_jobs" -gt 10 ] && stateful_jobs=10\n'
            'scripts/check_solidity_differential.sh --stateful --cases 64 --seed 2449 '
            '--jobs "$stateful_jobs" --output .lake/import-differential/stateful '
            '--shard-index "${{ matrix.shard }}" --shard-count 4'},
    {'name': 'Extended Solidity slice campaigns',
     'if': "(github.event_name == 'schedule' || github.event_name == 'workflow_dispatch') && matrix.shard == 0"},
])
SPEC['expected_job_strategy_fail_fast']['compiler-regressions'] = False
SPEC['expected_job_permissions'] = _insert_before(
    SPEC['expected_job_permissions'], 'route-compiler', 'build-compiler-binaries',
    {'actions': 'read', 'contents': 'read', 'id-token': 'write'})
SPEC['expected_job_permissions'] = _insert_before(
    SPEC['expected_job_permissions'], 'failure-hints', 'compiler-regressions',
    {'actions': 'read', 'contents': 'read', 'id-token': 'write'})
SPEC['expected_job_runs_on']['build-compiler-binaries'] = 'lean-auto-min8c-max16c-min16g-max32g-ubuntu-2604'
SPEC['expected_job_runs_on']['compiler-regressions'] = 'lean-auto-min8c-max16c-min16g-max32g-ubuntu-2604'
SPEC['expected_job_permissions'] = _insert_before(
    SPEC['expected_job_permissions'], 'route-build', 'build', {'contents': 'read', 'id-token': 'write'})
# `actions: read` lets ci_local_persistence.sh download the workspace artifacts
# from GitHub over many connections.
for _before, _job in (('build-compiler-binaries', 'build-audits'),
                      ('build-compiler-binaries', 'import-mutations'),
                      ('build-compiler-binaries', 'importer-differential'),
                      ('compiler-regressions', 'compiler-audits'),
                      ('failure-hints', 'foundry'),
                      ('failure-hints', 'foundry-patched'),
                      ('failure-hints', 'foundry-multi-seed')):
    SPEC['expected_job_permissions'] = _insert_before(
        SPEC['expected_job_permissions'], _before, _job, {'actions': 'read', 'contents': 'read'})
