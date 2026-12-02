| Module | Contents |
| --- | --- |
| `Source/AssumptionV2/TraceClosure.lean` | Typed refusal traces, receipt preservation, exact fuel/count accounting, and conditional completeness from the aggregate one-step inversion contract. |
| `Examples/Source/TraceClosure.lean` | Actual nonzero loop mutation trace and a control excluding skipped fuel. |

The aggregate owner must construct the concrete edge union and discharge every
operation and runtime-entry inversion case. These reusable composition results
do not establish the lowering target or freeze/binding acceptance.
