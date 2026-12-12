# Compiler transport proof components

Scoped intrinsic-program and abstract-machine results; see [their boundary](../feature-work/compiler-transport-proofs.md).

| Module | Holds |
|---|---|
| `Backend/Passes/*` | Typed compiler transport and control proof components. |
| `Backend/InternalFlow/{RuntimeFrameScopedSource,RuntimeFrameV3EffectfulScalarSource,RuntimeFrameV3EffectfulSourceCheck,RuntimeFrameV3FrozenScopeFamily,RuntimeFrameV3RecursiveScopeCheck,RuntimeFrameV3RecursiveScopeLaws,RuntimeFrameV3ScalarParentRestore,RuntimeFrameV3ScalarRecursiveAgreement,RuntimeFrameV3ScalarRecursiveCall,RuntimeFrameV3ScalarRecursiveSource,RuntimeFrameV3ScalarSourceCheck,RuntimeFrameV3ScalarSourceCheckLaws,RuntimeFrameV3ScalarUnwind}` | Internal-flow call checkpoints; scope and retained obligations are stated in each module. |
| `Optimizer/{Controls,Laws,Pass,RoadmapComposition}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
