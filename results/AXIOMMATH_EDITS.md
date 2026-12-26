# Changes to AxiomMath's files

`StacksProject/` is AxiomMath/Stacks at commit `f56a316` with the changes below (`AGENTS.md`, hard rule 8):
corrections where a definition or statement did not say what the Stacks Project says, and the repairs their
dependents needed.  Two rows, `overPresentation` and
`toMeromorphicSectionPresheaf_comp_genericPointComparisonPresheaf`, only make a definition and a proof cheap
to check.  The rows are a record; nothing is offered to AxiomMath.

Each changed file says at its head that it was changed, and each added file that it is not AxiomMath's (Apache
License 2.0, section 4 (b)).  AxiomMath's `LICENSE` and its own notices are unchanged.

| file | declaration | change | why (Stacks tag) | in upstream |
|---|---|---|---|---|
| `StacksFrontier/AlgebraicGeometry/Topologies/ModuleTypesOnSite.lean` | `SheafOfModules.IsCoherentOnSite` | the fields `isFiniteType` and `kernel_isFiniteType` (the sectionwise `PresheafOfModules.IsFiniteType`, one family covering the final object) are replaced by `extends IsFiniteTypeOnSite F` and `isFiniteTypeOnSite_relationsSheaf` | 03DL (8) asks for finite type in the sense of 03DL (5), a covering of every object; no theorem recorded that the two forms agree | no |
| same | `SheafOfModules.isCoherentOnSite_iff` | same statement, now a theorem through `isFiniteTypeOnSite_iff_isFiniteType_val` | 03DL (8) | no |
| same | `SheafOfModules.IsCoherentOnSite.isFiniteType`, `.kernel_isFiniteType` | the former projections, now an instance and a theorem with the same statements | 03DL (8) | no |
| same | `isFiniteTypeOnSite_iff_isFiniteType_val`, `hasFiniteGlobalGenerators_iff_exists_sections`, `hasFiniteGlobalGenerators_over_of_generates`, `hasFiniteGlobalGenerators_over_iff_exists_generates`, `isSheaf_relations`, `relationsSheaf`, `IsCoherentOnSite.mk'` | new; two imports added (`EpiLocallySurjective`, `PushforwardExact`) | 03DL (5), 03DE (5), 03DL (8) | no |
| same | `PresheafOfModules.relations`, the module docstring | docstrings describe the kernel and the new results | 03DL (8) | no |
| 21 dependents under `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/`, `StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/`, `StacksFrontier/AlgebraicGeometry/Spaces/` and `StacksFrontier/AlgebraicGeometry/Topologies/` | constructions of `IsCoherentOnSite` | built with `IsCoherentOnSite.mk'` instead of the old fields; two docstrings cite `isCoherentOnSite_iff`; no statement changes | repairs | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHom.lean` | `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso` | redefined as `asIso` of the canonical map `derivedTensorDualToSheafHom` at the canonical derived tensor product (invertible by `isIso_derivedTensorDualToSheafHom_of_isPerfect`), type unchanged; it was the diagonal of 0BYS followed by `RSheafHom(K, -)` of the right unitor | 08JJ is about the map of 08JD | no |
| same | `derivedDualTensorSheafHomIso_hom` | new `@[simp]` lemma: the isomorphism is the canonical map | 08JJ | no |
| same | `derivedDualTensorSheafHomIso_naturality`, `…_naturality_dual` | statements kept, proved from the naturalities of the canonical map | 08JJ | no |
| same | `derivedDualTensorGlobalSectionsEquiv` | the tag's text loses its disclaimer (it is now built from the canonical map) | 08JJ | no |
| same | `comp_square_row` (private), imports | removed (no use left); imports of `DerivedHomOfAHomotopyColimit` and `DerivedCompositionPerfect` added | 08JJ | no |
| same | `RingedSite.derivedDualTensorGlobalSectionsEquiv_apply` | new `@[simp]` theorem: the equivalence is `derivedTensorDualGlobalSectionsMap` at the canonical datum (`rfl`) | 08JJ (the isomorphism on H⁰ is the map 08JD induces) | no |
| same | `RingedSite.derivedDualTensorGlobalSectionsEquiv_naturality` | new theorem, `@[stacks 08JJ "the identification H⁰(C, M ⊗^L_O K^∨) = Hom_{D(O)}(K, M) is functorial in M"]` | 08JJ ("functorial … for M") | no |
| same | `RingedSite.derivedDualTensorGlobalSectionsEquiv_naturality_dual` | new theorem: contravariant naturality in perfect `K` | 08JJ | no |
| same | imports | `+ InternalHom.DerivedSectionsTargetNaturality` | 08JJ | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHomMap.lean` | `derivedDualTensorSheafHomTrans`, `…_app_app` | the components are the canonical maps of 08JD; `import all` dropped | 08JJ, 08JD | no |
| same | `derivedDualTensorSheafHomMap`, `…_natural`, `…_natural_dual`, `isIso_derivedDualTensorSheafHomMap_of_isPerfect` | removed (the diagonal map; no use left) | 08JJ | no |
| `StacksFrontier/AlgebraicGeometry/Spaces/Perfect/HomotopyColimitDualSections.lean` | `isIso_smallEtaleTensorDualHomTrans_app_of_isPerfect` | the proof uses `isIso_derivedTensorDualToSheafHom_of_isPerfect` | 08JJ | no |
| ten modules that describe the isomorphism of 08JJ (`Duals`, `DualTensorSheafHomCanonical`, `DualTensorDerivedLimit`, `DerivedTensorDualDevissage`, `DerivedTensorDualRepresentatives`, `DerivedHomOfAHomotopyColimit`, `TensorDualSheafHom`, `KoszulCechHomotopyColimit`, `KoszulLimitFormula`, `EffectiveCartierCanonicalDualTensor`) | docstrings | the descriptions of the isomorphism as the diagonal are corrected | 08JJ | no |
| `StacksFrontier/AlgebraicGeometry/Topologies/Etale.lean` | `AlgebraicGeometry.IsBigSchemeCutoff`, `.aleph0_lt`, `.exists_iso_of_size_le`; `IsBigSchemeCategory.hasPullbacks`, `.preservesPullbacks`; two instances on `StacksBigEtaleSite` | new: the conditions of 000J on a cutoff | 000J | no |
| same | `BigEtaleSite` | the fields `aleph0_lt_cutoff`, `cutoff_isStrongPrelimit`, `aleph0_lt_cutoff_cof` are replaced by the field `isBigSchemeCutoff`; the three are theorems under their names; docstring and tag say "size-bounded variant" | 021A (2): `Sch_α` as in 000J | no |
| `StacksFrontier/AlgebraicGeometry/Topologies/Fppf.lean` | `BigFppfSite` | the same field change; the tag 021R says "size-bounded variant" | 021R (2) | no |
| same | `IsFppfCoveringIn`, `StacksBigFppfSite` and its API | new: the big fppf site of Stacks, word for word | 021R | no |
| the modules `BigSite` under `StacksFrontier/AlgebraicGeometry/Topologies/` (`Zariski`, `H`, `Ph`, `Smooth`, `Syntomic`) | `BigZariskiSite`, `BigHSite`, `BigPHSite`, `BigSmoothSite`, `BigSyntomicSite` | the same field change: a big fppf or étale site is built on their cutoff | 020S, 0ETZ, 0DBJ, 03WY, 03X1 | no |
| `StacksFrontier/CategoryTheory/Limits/SizeCutoff.lean` | `sizeCutoffBound`, `sizeCutoff_of_forall_lt` | new: the bound of `exists_sizeCutoff_bound` has a name | 000J | no |
| `StacksFrontier/SetTheory/Cardinal/ClosurePoint.lean` | `exists_isStrongPrelimit_gt_forall_lt_cof_eq`, `…_cof_eq_aleph_one` | new; `exists_isStrongPrelimit_gt_forall_lt` is derived from them | 000J | no |
| `StacksFrontier/AlgebraicGeometry/Size/CutoffLimits.lean` | `exists_schemeBelow_countable_limits_colimits` | restated through `IsBigSchemeCutoff` | 000J | no |
| same | `isBigSchemeCutoff_of_forall_lt`, `exists_isBigSchemeCutoff_gt` and its three variants, `IsBigSchemeCutoff.hasLimit_iff`, `.preservesLimit`, `.isIso_limit_post` and the colimit versions, `IsBigSchemeCutoff.isBigSchemeCategory`, `exists_schemeBelow_representatives` | new; `essentiallySmall_sizeLT_size` becomes an instance | 000J | no |
| three new modules under `StacksFrontier/AlgebraicGeometry/Topologies/`: `StacksBigSiteOfCutoff`, `Etale/StacksBigSite`, `Fppf/StacksBigSite` | `cutoffRepresentatives`, `cutoffCoverings`, `BigEtaleSite.toStacksBigEtaleSite`, `BigFppfSite.toStacksBigFppfSite`, the two equivalences, the two correspondences of coverings | new: Stacks' big sites from the size-bounded ones | 000J, 000X, 021A, 021R | no |
| `Fppf/ContainingSet`, `Etale/Existence`, `H/ContainingSet` under `StacksFrontier/AlgebraicGeometry/Topologies/` | `BigFppfSite.ofCutoff`, `BigEtaleSite.ofCutoff`, `BigHSite.ofCutoff`, `ofSet`, `exists_containing` | the three hypotheses on `κ` become `IsBigSchemeCutoff κ`; the cutoff comes from `exists_schemeBelow_countable_limits_colimits` | repairs | no |
| `CoproductUniformAtlasSite`, `CoproductUniformAtlasCutoff` under `StacksFrontier/AlgebraicGeometry/Spaces/Descent/SpacesOverSpaces/` | `BigFppfSite.exists_cutoff_eq`, `exists_cutoff_isSingular`, `exists_cutoff_not_lt_cof` | hypotheses and conclusions state `IsBigSchemeCutoff κ`; the examples use a cutoff of cofinality `ℵ₁` | repairs | no |
| `StandardCoveringSieves` (big sites), `EtaleRestriction` (adequate modules) | `isBigSchemeCutoff_cutoff`, `Stacks.Adequate.BigSite.isBigSchemeCutoff` | new, for the repairs | repairs | no |
| the other files of the correction (53 in all) | constructions of the big sites, docstrings | the condition is supplied from the source site or from a chosen cutoff; no statement is weakened | repairs | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniqueness.lean` | `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso`, `tensorIso_refl`, `tensorIso_trans`, `tensorIso_symm`, `tensorIso_hom_app_app`, `tensorIso_hom_app_app_comp_toTensor`, `eq_tensorIso_hom` | new module: two data are identified by the unique natural isomorphism compatible with `toTensor` | 06YU, 0FPH (the derived tensor product with its canonical map, determined up to unique isomorphism) | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniquenessConstraints.lean` | `CategoryTheory.MonoidalCategory.reseatComparison_leftUnitor`, `Stacks.SheafOfModules.DerivedTensorProduct.tensorIso_eq_monoidalTensorIso`, `tensorIso_hom_app_app_comp_associatorGeneral`, `tensorIso_hom_app_comp_leftUnitor`, `tensorIso_hom_app_app_comp_unitIso` | new module: the comparison carries the constraints of one datum to those of the other | 0FPT | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniquenessTensorDual.lean` | `AlgebraicGeometry.RingedSite.tensorIso_hom_app_app_comp_derivedTensorMap`, `…_comp_derivedSheafHomComposition`, `…_comp_derivedTensorDualToSheafHom` | new module: the comparison carries the map of 08JD (and the composition of 0A98) of one datum to that of the other | 08JD, 0A98 | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/UniquenessCharacterization.lean` | `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.eq_tensorIso_hom` | new module: the comparison of `Uniqueness.lean` is the only natural transformation compatible with `toTensor` | 06YU, 0FPH | no |
| `StacksFrontier/Homology/Tor/DerivedTensorDatumUniqueness.lean` | `CochainComplex.DerivedTensor.DerivedTensorProduct.tensorIso`, `kFlatHomotopyQIso`, `kFlatComparison`, `restrictionLifting`, `kFlatTensorIso`, `comparison_naturality_left`/`_right`, `kFlatComparison_naturality_left`/`_right`, `kFlatComparison_trans_symm_naturality_left`/`_right`, `kFlatHomotopyQ_map_comp_kFlatHomotopyQIso_hom`, `tensorIso_hom_app_app_kFlatHomotopyQ`, `tensorIso_hom_app_app_comp_comparison`, `eq_tensorIso_hom`, `tensorIso_refl`, `tensorIso_trans`, `tensorIso_symm`, `tensorIso_hom_app_app_comp_rightUnitor_hom_app` | new module: uniqueness of the ring datum up to the unique isomorphism compatible with `comparison`, and transport of `rightUnitor` | 064M | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Interface.lean` | `Stacks.SheafOfModules.DerivedTensorProduct` | docstring: one sentence naming `tensorIso` | 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/OnARingedSite.lean` | `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct` | docstring: one sentence naming `tensorIso` | 06YU | no |
| `StacksFrontier.lean` | imports | `+` the four new modules of `DerivedTensor/` … `Homology/Tor/DerivedTensorDatumUniqueness` | — | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/CurriedToTotal.lean` | `Stacks.DerivedTensor.curriedToTotal` | new module: a family of maps $F(QK)(QL) \to Q(G(K)(L))$, natural in both variables, as a natural transformation of bifunctors | 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ToTensorCommShiftTwo.lean` | `curriedToTensor`, `curriedToTensor_app_app`, `ToTensorCommShift₂`, for `Stacks.SheafOfModules.DerivedTensorProduct` and for `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct` | new module: `toTensor` as a natural transformation of bifunctors, and the statement that `toTensor` commutes with the shifts of `tensor` and of the total complex in each variable (the condition missing from the datum) | 06YU | no |
| `StacksFrontier/Homology/KFlat/BifunctorToTensorCommShift.lean` | `CochainComplex.KFlatBifunctor.toTensorFirst`, `toTensorSecond`, `toTensorFirst_commShift`, `toTensorSecond_commShift` | new module: the canonical map of the derived bifunctor of a K-flat bifunctor commutes with the shifts | 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceToTensorCommShift.lean` | `derivedTensorProductConstruction_toTensorCommShift₂`, `canonicalDerivedTensorProduct_toTensorCommShift₂`, `Stacks.SheafOfModules.FreeSections.derivedTensorProduct_toTensorCommShift₂` | new module: the constructed data over a ringed site satisfy the condition | 06YU | no |
| `StacksFrontier/Homology/Tor/DerivedTensorComparisonCommShift.lean` | `CochainComplex.DerivedTensor.DerivedTensorProduct.ComparisonCommShift` | new module: the statement of the condition for the datum over a ring | 06YU | no |
| `StacksFrontier.lean` | imports | `+` the five new modules of the shift condition | — | no |
| `StacksFrontier/Homology/Tor/DerivedTensor.lean` | `CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct` | `commShift_left`/`commShift_right` are the commutation of `KFlatBifunctor.derivedBifunctor` of the total tensor complex (descended from `map₂CochainComplex`) transported along the isomorphism of the bifunctors, no longer `Classical.choose` out of `derivedTensor_exact_left/right`; `exact_left`/`exact_right` from the derived bifunctor's exactness | 0FNG (the shift of $\mathrm{Tot}$ and its sign), 064M | no |
| same | `derivedTensor_exact_left/right`, `kFlatTensorToDerived_exact_left`, `exists_commShift_isTriangulated_of_iso` (private) | removed (no use left) | 064M | no |
| same | `kFlatTensorSource`, `derivedComparison_naturality_left/right`, `derivedBifunctorLifting`, `derivedBifunctorCanonicalTensorIso`, `derivedBifunctorCanonicalTensorIso_hom_app_app` | moved here from `CanonicalTensorDerivedBifunctor.lean`, names and statements unchanged | 064M | no |
| same | `canonicalDerivedTensorProduct_commShift_left`, `canonicalDerivedTensorProduct_commShift_right` | new: the shift fields of the canonical datum | 0FNG | no |
| same | imports, module docstring | five imports added (no cycle); docstring describes the shift structure | — | no |
| `StacksFrontier/Homology/Tor/ModuleKFlatResolutions.lean` | `CochainComplex.DerivedTensor.OneSided.exists_kFlat_quasiIso`, `exists_kFlatLeft_quasiIso`, `moduleKFlatLocalizer_hasLeftResolutions`, `moduleKFlatLocalizerLeft_hasLeftResolutions` | new module: moved from `DerivedTensorComparisonLeft.lean` unchanged | 06Y4 | no |
| `StacksFrontier/Homology/Tor/DerivedTensorComparisonLeft.lean` | the four declarations above | removed (moved); imports `ModuleKFlatResolutions` | 06Y4 | no |
| `StacksFrontier/Homology/Tor/CanonicalTensorDerivedBifunctor.lean` | moved declarations; `canonicalTensorLifting`, `canonicalComparison_naturality_left/right` | removed (moved, or no user left); docstring and imports | 064M | no |
| `StacksFrontier/Homology/Tor/DerivedTensorComparisonCommShift.lean` | `CochainComplex.DerivedTensor.comparisonCommShift_canonicalDerivedTensorProduct`, `canonicalDerivedTensorProduct_comparison_hom` | new: the canonical datum satisfies `ComparisonCommShift` | 0FNG, 064M | no |
| `StacksFrontier.lean` | imports | `+ Homology.Tor.ModuleKFlatResolutions` | — | no |
| `StacksFrontier/Homology/Tor/DerivedTensor.lean` | the shift condition as a field | the shift structure descended from `Tot` (rows above); field `commShift₂` replaces `commShift_left`/`commShift_right` (kept as `abbrev` projections); fields `comparison_commShift_left/_right`; canonical datum via `CommShift₂.ofIsoInt` | 0FNG, 06YU | no |
| `StacksFrontier/Homology/Tor/DerivedTensorComparisonCommShift.lean` | the shift condition as a field | `ComparisonCommShift` read off the fields (`DerivedTensorProduct.comparisonCommShift`); canonical theorem a corollary | 0FNG, 06YU | no |
| `StacksFrontier/Homology/Tor/DerivedTensorComparisonShiftTransport.lean` (new) | the shift condition as a field | transport of the comparison's shift compatibility along an isomorphism with `KFlatBifunctor.derivedBifunctor` | 0FNG, 06YU | no |
| `StacksFrontier/Homology/Tor/DerivedTensorDatumUniquenessCommShift.lean` (new) | the shift condition as a field | ring `tensorIso` commutes with the shifts | 0FNG, 06YU | no |
| `StacksFrontier/Homology/Tor/DerivedTensorDatumUniquenessAssociator.lean` (new) | the shift condition as a field | ring `tensorIso` carries `derivedAssociatorIso` | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Interface.lean` | the shift condition as a field | field `toTensor_commShift₂` | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/OnARingedSite.lean` | the shift condition as a field | field `toTensor_commShift₂` | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ToTensorCommShiftTwo.lean` | the shift condition as a field | `toTensorCommShift₂` reads the condition off the field (both structures) | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Assembly.lean` | the shift condition as a field | `toTensorCurried`; `derivedTensorProductOfExact`, `nonempty_derivedTensorProduct_of_exact` take `hts` | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ToTensorCurriedCommShift.lean` (new) | the shift condition as a field | `toTensorCurried_commShift₂Int` | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Existence.lean`, `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ComparisonCommShift.lean`, `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorFlipCommShift.lean` | the shift condition as a field | supply `toTensorCurried_commShift₂Int` | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceOnARingedSite.lean`, `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceFreeSections.lean` | the shift condition as a field | fill the field with the proofs of the commutation with the shifts (`existsKFlatLeftRes` moved in) | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceToTensorCommShift.lean` | the shift condition as a field | its theorems read the field | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniquenessCommShift.lean` (new) | the shift condition as a field | site `tensorIso` commutes with the shifts (both structures) | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/CanonicalBifunctorComparison.lean`, `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RightTExactness.lean`, `StacksFrontier/AlgebraicGeometry/RelativeTorAmplitudeAffine.lean`, `…/DerivedQCoh/OpenLift/SupportedPerfectLift.lean`, `…/Cohomology/TorAmplitude/BoundedBelowOnARingedSpace.lean`, `…/Cohomology/PerfectComplexes/DerivedTensorDatumBridge.lean`, `…/Cohomology/InternalHom/DerivedDualOfAPerfectObject.lean`, `…/Cohomology/InternalHom/DerivedTensorInternalHom.lean` | the shift condition as a field | copy the new field | 0FNG, 06YU | no |
| `StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstructibleComplexes/CanonicalDerivedTensorGeneral/ToTensorExactness.lean` | the shift condition as a field | `toTensorCurriedGeneral`; `derivedTensorProductOfExactGeneral`, `nonempty_…_general` take `hts` | 0FNG, 06YU | no |
| `StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstructibleComplexes/CanonicalDerivedTensorGeneral/Existence.lean` | the shift condition as a field | `toTensorCurriedGeneral_commShift₂Int`, supplied to its callers | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Localization/BifunctorCommShiftTwoOfResolution.lean` (new) | the shift condition as a field | `Localization.commShift₂Int_of_lifting₂` | 0FNG, 06YU | no |
| `StacksFrontier/CategoryTheory/Shift/CommShiftTwoOfComparison.lean` (new) | the shift condition as a field | `NatTrans.commShift₂Int_of_comp_eq` | 0FNG, 06YU | no |
| `StacksFrontier.lean` | the shift condition as a field | root imports of the new modules | 0FNG, 06YU | no |
| `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentFinitePresentation.lean` | `overPresentation` | the last line applies `r.ofEpi` through a function of an arbitrary isomorphism; same type and value, equal by `rfl` | written so that the kernel checks it cheaply when all bodies are visible, as in the comparator (no Stacks tag) | no |
| `StacksFrontier/AlgebraicGeometry/MeromorphicGenericPointDecomposition/Globalization.lean` | `toMeromorphicSectionPresheaf_comp_genericPointComparisonPresheaf` | proof replaced, statement unchanged; three private lemmas added before it (`toMeromorphicSectionPresheaf_comp_map_counitHom`, `toGenericPointStalkKModuleUnit_def`, `genericPointComparisonPresheaf_def`) | kernel time and memory: with all bodies visible, upstream's proof takes 50 minutes and 18 GB, this one 47 seconds and 10 GB (used for 0EMF (2)) | no |

## Files changed

These 108 files of AxiomMath/Stacks (commit `f56a316`) were modified in this repository; paths are relative to
`StacksProject/`.

* `StacksFrontier.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentFinitePresentation.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalOnCover/Coherence.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalTypesUnderSpecialCocontinuous.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceClosure.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceCokernels.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceFiniteFamilies.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceSums.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorDualSheafHom.lean`
* `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UniverseLift.lean`
* `StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/EtaleRestriction.lean`
* `StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/ProductAlgebra.lean`
* `StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/SupportedPerfectLift.lean`
* `StacksFrontier/AlgebraicGeometry/Descent/AffineBaseEtaleDescent.lean`
* `StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallSiteCoherenceAgreement.lean`
* `StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallSiteCoherenceOnSiteAgreement.lean`
* `StacksFrontier/AlgebraicGeometry/Descent/CoveringSieveQuasiAffineDescent.lean`
* `StacksFrontier/AlgebraicGeometry/Descent/FpqcAffineChart.lean`
* `StacksFrontier/AlgebraicGeometry/Descent/SurjectiveFlatDescent.lean`
* `StacksFrontier/AlgebraicGeometry/Descent/ZariskiCoverSizeBound.lean`
* `StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierCanonicalDualTensor.lean`
* `StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstructibleComplexes/CanonicalDerivedTensorGeneral/Existence.lean`
* `StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstructibleComplexes/CanonicalDerivedTensorGeneral/ToTensorExactness.lean`
* `StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/KoszulCechHomotopyColimit.lean`
* `StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/KoszulLimitFormula.lean`
* `StacksFrontier/AlgebraicGeometry/FormalSpace/Affine/FiniteTypeClassification/IdealBasis.lean`
* `StacksFrontier/AlgebraicGeometry/FormalSpace/TautNotRepresentable.lean`
* `StacksFrontier/AlgebraicGeometry/FormalSpace/TautRepresentableBoundedStages.lean`
* `StacksFrontier/AlgebraicGeometry/MeromorphicGenericPointDecomposition/Globalization.lean`
* `StacksFrontier/AlgebraicGeometry/RelativeTorAmplitudeAffine.lean`
* `StacksFrontier/AlgebraicGeometry/Size/Cutoff.lean`
* `StacksFrontier/AlgebraicGeometry/Size/CutoffLimits.lean`
* `StacksFrontier/AlgebraicGeometry/Size/FiniteTypeCount.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/CoherentDerivedInternalHomCoherence.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/CoherentModuleUniverseDescent.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/CoherentModules.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/CoherentNoetherian.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/CoherentUniverseDescent.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/CoproductCutoffSharp.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/DerivedDuality/ZariskiPseudoCoherent.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Descent/SpacesOverSpaces/CoproductUniformAtlasCutoff.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Descent/SpacesOverSpaces/CoproductUniformAtlasSite.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/FiniteUnionRepresentable.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Flat/ImpurityAffineLimitDescent.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Flat/PurityAscentSpecStalk.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Flat/SpecStalkAffineNhdsSystem.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Perfect/HomotopyColimitDualSections.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentStructureSheaf.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafChartFromDiagonal.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleSchemeFlatPullbackExact.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/SquareZeroExtensionChartSite.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Topologies/BigPhEtaleSchemeSlices.lean`
* `StacksFrontier/AlgebraicGeometry/Spaces/Topologies/BigPhSpaceSiteOfFppfSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/BigSites/BaseTopologyComparison.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/BigSites/StandardCoveringSieves.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/BigFppfSiteCofinality.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/ChosenCoarserSites.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/CommonBigSites.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/EtaleSiteOfFppfSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/FppfToEtaleSquares.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/HToEtaleSquares.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/PhToEtaleSquares.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/PhToFppfComparison.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/CoherentExtensionOnSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/CoherentInternalHomOnSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/CoherentKernelOnSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/CoherentRestrictScalars.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/CoherentSectionUniverseLift.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Etale.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Etale/Existence.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Fppf.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Fppf/ContainingSet.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Fppf/EnlargementAboveCardinal.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/DescentSizeBound.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/H/BigSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/H/ContainingSet.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/ModuleTypesOnSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Ph/BigSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Smooth/BigSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Syntomic/BigSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Zariski/BigSite.lean`
* `StacksFrontier/CategoryTheory/Limits/SizeCutoff.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorFlipCommShift.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Assembly.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/CanonicalBifunctorComparison.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ComparisonCommShift.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Existence.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceFreeSections.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceOnARingedSite.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Interface.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/OnARingedSite.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RightTExactness.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomOfAHomotopyColimit.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorDualDevissage.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorDualRepresentatives.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorDerivedLimit.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHom.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHomCanonical.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHomMap.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/Duals.lean`
* `StacksFrontier/Homology/Tor/CanonicalTensorDerivedBifunctor.lean`
* `StacksFrontier/Homology/Tor/DerivedTensor.lean`
* `StacksFrontier/Homology/Tor/DerivedTensorComparisonLeft.lean`
* `StacksFrontier/SetTheory/Cardinal/ClosurePoint.lean`
* `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedDualOfAPerfectObject.lean`
* `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorInternalHom.lean`
* `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/DerivedTensorDatumBridge.lean`
* `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BoundedBelowOnARingedSpace.lean`

These 21 files were added.

* `StacksFrontier/AlgebraicGeometry/Topologies/Etale/StacksBigSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/Fppf/StacksBigSite.lean`
* `StacksFrontier/AlgebraicGeometry/Topologies/StacksBigSiteOfCutoff.lean`
* `StacksFrontier/CategoryTheory/Localization/BifunctorCommShiftTwoOfResolution.lean`
* `StacksFrontier/CategoryTheory/Shift/CommShiftTwoOfComparison.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/CurriedToTotal.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniqueness.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniquenessCommShift.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniquenessConstraints.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DatumUniquenessTensorDual.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceToTensorCommShift.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ToTensorCommShiftTwo.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ToTensorCurriedCommShift.lean`
* `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/UniquenessCharacterization.lean`
* `StacksFrontier/Homology/KFlat/BifunctorToTensorCommShift.lean`
* `StacksFrontier/Homology/Tor/DerivedTensorComparisonCommShift.lean`
* `StacksFrontier/Homology/Tor/DerivedTensorComparisonShiftTransport.lean`
* `StacksFrontier/Homology/Tor/DerivedTensorDatumUniqueness.lean`
* `StacksFrontier/Homology/Tor/DerivedTensorDatumUniquenessAssociator.lean`
* `StacksFrontier/Homology/Tor/DerivedTensorDatumUniquenessCommShift.lean`
* `StacksFrontier/Homology/Tor/ModuleKFlatResolutions.lean`
