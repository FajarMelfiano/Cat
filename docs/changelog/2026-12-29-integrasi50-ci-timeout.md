# integrasi50 CI timeout budget

The Linux ASan ctest job on PR #156 failed while the other three Linux
jobs passed. Locally the same instrumented ctest run passes 17/17, with
`native-direct-integration` taking 206.95s against its 240s ctest cap —
a margin a slower CI runner can erase. Its timeout budget is now 600s,
the same as property-fuzz and overflow. No test case is skipped,
shortened, or weakened.
