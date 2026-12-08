# Changes to AxiomMath's files

`StacksProject/` is AxiomMath/Stacks at commit `f56a316`, with the changes listed here
(`AGENTS.md`, hard rule 8): corrections of definitions and statements that did not say what the
Stacks Project says, and the repairs their dependents needed.  Each row is offered to AxiomMath
and leaves this list when a merge of `upstream` brings it.

| file | declaration | change | why (Stacks tag) | upstream |
|---|---|---|---|---|
| `StacksFrontier/AlgebraicGeometry/Topologies/ModuleTypesOnSite.lean` | `SheafOfModules.IsCoherentOnSite` | the fields `isFiniteType` and `kernel_isFiniteType` (the sectionwise `PresheafOfModules.IsFiniteType`, one family covering the final object) are replaced by `extends IsFiniteTypeOnSite F` and `isFiniteTypeOnSite_relationsSheaf` | 03DL (8) asks for finite type in the sense of 03DL (5), a covering of every object; no theorem recorded that the two forms agree | to offer |
| same | `SheafOfModules.isCoherentOnSite_iff` | same statement, now a theorem through `isFiniteTypeOnSite_iff_isFiniteType_val` | 03DL (8) | to offer |
| same | `SheafOfModules.IsCoherentOnSite.isFiniteType`, `.kernel_isFiniteType` | the former projections, now an instance and a theorem with the same statements | 03DL (8) | to offer |
| same | `isFiniteTypeOnSite_iff_isFiniteType_val`, `hasFiniteGlobalGenerators_iff_exists_sections`, `hasFiniteGlobalGenerators_over_of_generates`, `hasFiniteGlobalGenerators_over_iff_exists_generates`, `isSheaf_relations`, `relationsSheaf`, `IsCoherentOnSite.mk'` | new; two imports added (`EpiLocallySurjective`, `PushforwardExact`) | 03DL (5), 03DE (5), 03DL (8) | to offer |
| same | `PresheafOfModules.relations`, the module docstring | docstrings describe the kernel and the new results | 03DL (8) | to offer |
| 21 dependents under `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/`, `StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/`, `StacksFrontier/AlgebraicGeometry/Spaces/` and `StacksFrontier/AlgebraicGeometry/Topologies/` | constructions of `IsCoherentOnSite` | built with `IsCoherentOnSite.mk'` instead of the old fields; two docstrings cite `isCoherentOnSite_iff`; no statement changes | repairs | to offer |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHom.lean` | `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso` | redefined as `asIso` of the canonical map `derivedTensorDualToSheafHom` at the canonical derived tensor product (invertible by `isIso_derivedTensorDualToSheafHom_of_isPerfect`), type unchanged; it was the diagonal of 0BYS followed by `RSheafHom(K, -)` of the right unitor | 08JJ is about the map of 08JD | to offer |
| same | `derivedDualTensorSheafHomIso_hom` | new `@[simp]` lemma: the isomorphism is the canonical map | 08JJ | to offer |
| same | `derivedDualTensorSheafHomIso_naturality`, `…_naturality_dual` | statements kept, proved from the naturalities of the canonical map | 08JJ | to offer |
| same | `derivedDualTensorGlobalSectionsEquiv` | the tag's text loses its disclaimer (it is now built from the canonical map) | 08JJ | to offer |
| same | `comp_square_row` (private), imports | removed (no use left); imports of `DerivedHomOfAHomotopyColimit` and `DerivedCompositionPerfect` added | 08JJ | to offer |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHomMap.lean` | `derivedDualTensorSheafHomTrans`, `…_app_app` | the components are the canonical maps of 08JD; `import all` dropped | 08JJ, 08JD | to offer |
| same | `derivedDualTensorSheafHomMap`, `…_natural`, `…_natural_dual`, `isIso_derivedDualTensorSheafHomMap_of_isPerfect` | removed (the diagonal map; no use left) | 08JJ | to offer |
| `StacksFrontier/AlgebraicGeometry/Spaces/Perfect/HomotopyColimitDualSections.lean` | `isIso_smallEtaleTensorDualHomTrans_app_of_isPerfect` | the proof uses `isIso_derivedTensorDualToSheafHom_of_isPerfect` | 08JJ | to offer |
| ten modules that describe the isomorphism of 08JJ (`Duals`, `DualTensorSheafHomCanonical`, `DualTensorDerivedLimit`, `DerivedTensorDualDevissage`, `DerivedTensorDualRepresentatives`, `DerivedHomOfAHomotopyColimit`, `TensorDualSheafHom`, `KoszulCechHomotopyColimit`, `KoszulLimitFormula`, `EffectiveCartierCanonicalDualTensor`) | docstrings | the descriptions of the isomorphism as the diagonal are corrected | 08JJ | to offer |
