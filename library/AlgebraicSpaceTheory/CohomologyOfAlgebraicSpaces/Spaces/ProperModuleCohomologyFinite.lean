/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperModuleCohomologyFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChowTwistWitness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardBaseScalars
public import Preliminaries.DerivedCategories.RightDerivedModuleFinite
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Algebraization
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Finiteness of the cohomology of a coherent module on a proper algebraic space

Let `A` be a Noetherian ring, `f : X ⟶ Spec A` a proper morphism of algebraic spaces and `F` a
coherent module on `X`. The cohomology groups `H^i(X, F)` are finite `A`-modules.

## Main results

* `AlgebraicGeometry.Space.hasFiniteCohomologyOver_of_isProper`: a coherent module has finite
  cohomology along a proper morphism to an affine Noetherian scheme.
* `AlgebraicGeometry.Space.moduleFinite_cohomology_of_isProper`: the cohomology groups of a coherent
  module on a proper algebraic space over a Noetherian ring `A` are finite `A`-modules.

## References

* [Stacks Project, Tag 08AS](https://stacks.math.columbia.edu/tag/08AS)
* [Stacks Project, Tag 08AR](https://stacks.math.columbia.edu/tag/08AR)
* [Stacks Project, Tag 08AN](https://stacks.math.columbia.edu/tag/08AN)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u})
    (hA : B.Contains (Spec (.of A)))

section Finite

open CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

variable (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 5000] enoughInjectives_modules

/-- The ring of functions on an affine Noetherian scheme of the site is Noetherian. -/
private theorem isNoetherianRing_chartRing_idEtaleChart (V : BigFppfOver B S hS)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V)] :
    IsNoetherianRing (chartRing B S hS (yoneda.obj V) (isAlgebraicSpace_yoneda B S hS V)
      (idEtaleChart B S hS V)) :=
  have h : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  h

/-- Let `V` be an affine Noetherian scheme of the site and `f : X ⟶ V` a proper morphism. A coherent
module on `X` has finite cohomology along `f`. -/
theorem hasFiniteCohomologyOver_of_isProper (V : BigFppfOver B S hS)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V)] {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ : AlgebraicSpaces B S hS))
    (hf : IsProper B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : IsCoherent B S hS X.1 X.2 F) : HasFiniteCohomologyOver B S hS V f F := by
  have := isNoetherianRing_chartRing_idEtaleChart B S hS V hV
  have := modulePushforward_additive B S hS f
  have : (SheafOfModules.evaluation ((DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS (yoneda.obj V) (isAlgebraicSpace_yoneda B S hS V)).O))
      (op (idEtaleChart B S hS V))).Additive :=
    ⟨fun {_ _ _ _} ↦ rfl⟩
  let Q := modulePushforward B S hS f ⋙ SheafOfModules.evaluation
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj V)
      (isAlgebraicSpace_yoneda B S hS V)).O)) (op (idEtaleChart B S hS V))
  refine property_of_isCoherent_of_devissage B S hS X
    (isNoetherian_of_isProper_toAffine B S hS V hV f hf) (HasFiniteCohomologyOver B S hS V f)
    (fun M hM p ↦ ?_) (fun E hE _ _ _ ↦ ⟨fun h₁ h₃ n ↦ ?_, fun h₂ h₃ n ↦ ?_,
      fun h₁ h₂ n ↦ ?_⟩) (fun M r hr hP p ↦ ?_)
    (hasCoherentWitnessOnIntegralSubspaces_hasFiniteCohomologyOver B S hS V hV f hf) F hF
  · have := ModuleCat.isZero_iff_subsingleton.1 (Functor.map_isZero (Q.rightDerived p) hM)
    have : Finite ((Q.rightDerived p).obj M) := Finite.of_subsingleton
    infer_instance
  · exact DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_X₂ Q hE n (h₁ n) (h₃ n)
  · rcases n with _ | n
    · exact DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_zero_X₁ Q hE (h₂ 0)
    · exact DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_succ_X₁ Q hE n
        (h₃ n) (h₂ (n + 1))
  · exact DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_X₃ Q hE n (h₂ n)
      (h₁ (n + 1))
  · exact DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_of_retract Q
      (biproduct.ι (fun _ : Fin r ↦ M) ⟨0, hr⟩) (biproduct.π (fun _ : Fin r ↦ M) ⟨0, hr⟩)
      (biproduct.ι_π_self _ _) p (hP p)

end Finite

section General

open CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B} {S : Scheme.{u}} {hS : B.Contains S} (V : BigFppfOver B S hS)

/-- The bijection between the global sections of `f_* M` and of `M` is natural in `M`. -/
theorem modulePushforwardSectionsEquiv_symm_sectionsMap
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) {M M' : Modules.{u, u} B S hS X.1 X.2}
    (φ : M ⟶ M') (s : M.sections) :
    (modulePushforwardSectionsEquiv B S hS f M').symm (SheafOfModules.sectionsMap φ s) =
      SheafOfModules.sectionsMap ((modulePushforward B S hS f).map φ)
        ((modulePushforwardSectionsEquiv B S hS f M).symm s) := by
  apply (modulePushforwardSectionsEquiv B S hS f M').injective
  rw [Equiv.apply_symm_apply, modulePushforwardSectionsEquiv_naturality, Equiv.apply_symm_apply]

/-- The global sections of `M` are the sections of `f_* M` over `V`, for `f : X ⟶ V`. -/
def globalSectionsEquivPushforwardSections {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ :
      AlgebraicSpaces B S hS)) (M : Modules.{u, u} B S hS X.1 X.2) :
    M.sections ≃ ULift.{u + 1}
      (((modulePushforward B S hS f).obj M).val.obj
        (op (idEtaleChart B S hS V))) :=
  ((modulePushforwardSectionsEquiv B S hS f M).symm.trans
    (DCAG.Cohomology.SiteModules.globalSectionsEquivOfIsInitial _ _ _
      (isTerminalIdEtaleChart B S hS V).op)).trans
    Equiv.ulift.symm

/-- The bijection `globalSectionsEquivPushforwardSections` is the value at the identity chart of
`V`. -/
theorem globalSectionsEquivPushforwardSections_apply {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ :
      AlgebraicSpaces B S hS)) (M : Modules.{u, u} B S hS X.1 X.2)
    (s : M.sections) :
    globalSectionsEquivPushforwardSections V f M s =
      ULift.up (((modulePushforwardSectionsEquiv B S hS f M).symm s).eval
        (op (idEtaleChart B S hS V))) :=
  rfl

/-- The bijection `globalSectionsEquivPushforwardSections` is natural in the module. -/
theorem globalSectionsEquivPushforwardSections_sectionsMap
    {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ :
      AlgebraicSpaces B S hS)) {M M' : Modules.{u, u} B S hS X.1 X.2}
    (φ : M ⟶ M') (s : M.sections) :
    globalSectionsEquivPushforwardSections V f M' (SheafOfModules.sectionsMap φ s) =
      ULift.up (((modulePushforward B S hS f).map φ).val.app
        (op (idEtaleChart B S hS V))
        (globalSectionsEquivPushforwardSections V f M s).down) := by
  exact (globalSectionsEquivPushforwardSections_apply V f M' _).trans
    (congrArg (fun t : ((modulePushforward B S hS f).obj M').sections ↦
      ULift.up (t.eval (op (idEtaleChart B S hS V))))
      (modulePushforwardSectionsEquiv_symm_sectionsMap f φ s))

end General

/-! ### Cohomology over a ring -/

section ProperFinite

open CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

variable {A B hA} (V : BigFppfOver B (Spec (.of A)) hA)

/-- The ring homomorphism from `A` to the functions on the identity chart of a scheme `V` over `Spec
A`. -/
abbrev idEtaleChartBaseRingHom :
    A →+* ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B (Spec (.of A)) hA
      (yoneda.obj V) (isAlgebraicSpace_yoneda B (Spec (.of A)) hA V)).O)).obj.obj
      (op (idEtaleChart B (Spec (.of A)) hA V)) :=
  (globalSectionEval _ (op (idEtaleChart B (Spec (.of A)) hA V))).comp
    (baseRingHom A B hA (yoneda.obj V) (isAlgebraicSpace_yoneda B (Spec (.of A)) hA V))

/-- The functions on the identity chart of `Spec A` are `A`. -/
theorem bijective_baseChartRingHom_baseObject :
    Function.Bijective (idEtaleChartBaseRingHom (A := A) (hA := hA) (Over.mk (𝟙 (B.obj hA)))) := by
  change Function.Bijective ((Scheme.ΓSpecIso (.of A)).inv ≫ Scheme.Γ.map (B.inclusion.map
    (𝟙 (B.obj hA))).op).hom
  exact (ConcreteCategory.bijective_of_isIso (Scheme.Γ.map (B.inclusion.map
    (𝟙 (B.obj hA))).op)).comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv)

/-- The global sections of a module on `X`, as an `A`-module. -/
abbrev globalSectionsOverBase (X : AlgebraicSpaces B (Spec (.of A)) hA) :
    Modules.{u, u} B (Spec (.of A)) hA X.1 X.2 ⥤ ModuleCat.{u + 1} A :=
  globalSectionsFunctor.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B (Spec (.of A)) hA X.1 X.2).O)) ⋙
    ModuleCat.restrictScalars (baseRingHom A B hA X.1 X.2)

/-- The sections of `f_* M` over `V`, as an `A`-module, for `f : X ⟶ V`. -/
abbrev pushforwardSectionsOverBase {X : AlgebraicSpaces B (Spec (.of A)) hA}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B (Spec (.of A)) hA V⟩ :
      AlgebraicSpaces B (Spec (.of A)) hA)) :
    Modules.{u, u} B (Spec (.of A)) hA X.1 X.2 ⥤ ModuleCat.{u + 1} A :=
  (modulePushforward B (Spec (.of A)) hA f ⋙
    SheafOfModules.evaluation.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B (Spec (.of A)) hA (yoneda.obj V)
        (isAlgebraicSpace_yoneda B (Spec (.of A)) hA V)).O))
      (op (idEtaleChart B (Spec (.of A)) hA V))) ⋙
    (ModuleCat.restrictScalars.{u} (idEtaleChartBaseRingHom V) ⋙ ModuleCat.uliftFunctor.{u + 1} A)

/-- The global sections of `M` are the sections of `f_* M` over `V`, as `A`-modules, for `f : X ⟶
V`. -/
def globalSectionsLinearEquivPushforwardSections {X : AlgebraicSpaces B (Spec (.of A)) hA}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B (Spec (.of A)) hA V⟩ :
      AlgebraicSpaces B (Spec (.of A)) hA)) (M : Modules.{u, u} B (Spec (.of A)) hA X.1 X.2) :
    (globalSectionsOverBase X).obj M ≃ₗ[A] (pushforwardSectionsOverBase V f).obj M where
  toEquiv := globalSectionsEquivPushforwardSections V f M
  map_add' s t := by
    have h := (((globalSectionsModulePushforwardIso B (Spec (.of A)) hA f).app M).inv.hom).map_add
      s t
    exact congrArg ULift.up (congrArg (fun z : ((modulePushforward B (Spec (.of A)) hA f).obj
      M).sections ↦ z.eval (op (idEtaleChart B (Spec (.of A)) hA V))) h)
  map_smul' a s := by
    have hs : (a • s : (globalSectionsOverBase X).obj M) =
        SheafOfModules.sectionsMap (globalSmul _ (baseRingHom A B hA X.1 X.2 a) M) s :=
      Subtype.ext (funext fun _ ↦ rfl)
    refine (congrArg (globalSectionsEquivPushforwardSections V f M) hs).trans ?_
    exact (globalSectionsEquivPushforwardSections_sectionsMap V f _ s).trans
      (congrArg (fun ψ ↦ ULift.up (ψ.val.app (op (idEtaleChart B (Spec (.of A)) hA V))
        (globalSectionsEquivPushforwardSections V f M s).down))
        (modulePushforward_map_globalSmul_baseRingHom A B hA f M a))

/-- For `f : X ⟶ V`, the isomorphism of the functor `M ↦ Γ(X, M)` with `M ↦ Γ(V, f_* M)`, with
values in `A`-modules. -/
def globalSectionsOverBaseIso {X : AlgebraicSpaces B (Spec (.of A)) hA}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B (Spec (.of A)) hA V⟩ :
      AlgebraicSpaces B (Spec (.of A)) hA)) :
    globalSectionsOverBase X ≅ pushforwardSectionsOverBase V f :=
  NatIso.ofComponents
    (fun M ↦ (globalSectionsLinearEquivPushforwardSections V f M).toModuleIso)
    (fun {M M'} φ ↦ by
      ext s
      exact globalSectionsEquivPushforwardSections_sectionsMap V f φ s)

/-- Restriction of scalars along a ring homomorphism is exact. -/
private theorem restrictScalars_preservesFinite.{v, w, w'} {R : Type w} {S : Type w'}
    [CommRing R] [CommRing S] (f : R →+* S) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{v} f) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars.{v} f) ∧
        (ModuleCat.restrictScalars.{v} f).PreservesHomology :=
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{v} f) :=
    ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
  have : PreservesFiniteColimits (ModuleCat.restrictScalars.{v} f) :=
    ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
  ⟨‹_›, ‹_›, Functor.preservesHomologyOfExact _⟩

/-- Let `φ : A ⟶ R` be a surjective ring homomorphism and `Q` an additive functor to `R`-modules. If
the value of the `i`-th right derived functor of `Q` at `F` is a finite `R`-module, then that of `Q`
with values in `A`-modules, in a larger universe, is a finite `A`-module. -/
private theorem moduleFinite_rightDerived_comp_restrictScalars.{r, w', v₁, u₁}
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C] {A R : Type r}
    [CommRing A] [CommRing R] (φ : A →+* R) (hφ : Function.Surjective φ)
    (Q : C ⥤ ModuleCat.{r} R) [Q.Additive] (i : ℕ) (F : C)
    (h : Module.Finite R ((Q.rightDerived i).obj F)) :
    Module.Finite A (((Q ⋙ ModuleCat.restrictScalars.{r} φ ⋙
      ModuleCat.uliftFunctor.{w'} A).rightDerived i).obj F) := by
  let E := ModuleCat.restrictScalars.{r} φ ⋙ ModuleCat.uliftFunctor.{w'} A
  obtain ⟨_, _, _⟩ := restrictScalars_preservesFinite.{r} φ
  have : PreservesFiniteLimits E := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits E := comp_preservesFiniteColimits _ _
  have : E.PreservesHomology := Functor.preservesHomologyOfExact _
  have h₁ : Module.Finite A ((ModuleCat.restrictScalars.{r} φ).obj ((Q.rightDerived i).obj F)) := by
    let l : ((ModuleCat.restrictScalars.{r} φ).obj ((Q.rightDerived i).obj F)) →ₛₗ[φ]
        ((Q.rightDerived i).obj F) :=
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : RingHomSurjective φ := ⟨hφ⟩
    exact (l.finite_iff_of_bijective Function.bijective_id).2 h
  have h₂ : Module.Finite A ((Q.rightDerived i ⋙ E).obj F) :=
    Module.Finite.equiv ULift.moduleEquiv.symm
  exact Module.Finite.equiv ((Functor.rightDerivedCompIso Q E i).app F).symm.toLinearEquiv

attribute [local instance] hasInjectiveResolutions_modules in
/-- Let `A` be a Noetherian ring, `f : X ⟶ Spec A` a proper morphism of algebraic spaces and `F` a
coherent module on `X`. Then `H^i(X, F)` is a finite `A`-module for every `i`. -/
@[stacks 08AS]
theorem moduleFinite_cohomology_of_isProper [IsNoetherianRing A]
    (X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B (Spec (.of A)) hA X)
    (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hA)))) (hf : IsProper B (Spec (.of A)) hA f)
    (F : Modules.{u, u} B (Spec (.of A)) hA X hX) [IsCoherent B (Spec (.of A)) hA X hX F]
    (i : ℕ) :
    Module.Finite A ((ModuleCat.restrictScalars (baseRingHom A B hA X hX)).obj
      (((globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)).rightDerived
          i).obj F)) := by
  let V : BigFppfOver B (Spec (.of A)) hA := Over.mk (𝟙 (B.obj hA))
  let g : (⟨X, hX⟩ : AlgebraicSpaces B (Spec (.of A)) hA) ⟶
      (⟨yoneda.obj V, isAlgebraicSpace_yoneda B (Spec (.of A)) hA V⟩ :
        AlgebraicSpaces B (Spec (.of A)) hA) := ObjectProperty.homMk f
  have hV : IsAffine ((BigFppfOver.toScheme B (Spec (.of A)) hA).obj V) :=
    inferInstanceAs (IsAffine (Spec (.of A)))
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B (Spec (.of A)) hA).obj V) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of A)))
  have hfin := hasFiniteCohomologyOver_of_isProper B (Spec (.of A)) hA V hV g hf F inferInstance i
  have := modulePushforward_additive B (Spec (.of A)) hA g
  let O := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B (Spec (.of A)) hA
    (yoneda.obj V) (isAlgebraicSpace_yoneda B (Spec (.of A)) hA V)).O)
  have : (SheafOfModules.evaluation.{u} O (op (idEtaleChart B (Spec (.of A)) hA V))).Additive :=
    ⟨fun {_ _ _ _} ↦ rfl⟩
  obtain ⟨_, _, _⟩ := restrictScalars_preservesFinite.{u + 1} (baseRingHom A B hA X hX)
  let E := ModuleCat.restrictScalars.{u} (idEtaleChartBaseRingHom V) ⋙
    ModuleCat.uliftFunctor.{u + 1} A
  let Q := modulePushforward B (Spec (.of A)) hA g ⋙
    SheafOfModules.evaluation.{u} O (op (idEtaleChart B (Spec (.of A)) hA V))
  let Γ := globalSectionsFunctor.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)
  have e₁ := (Functor.rightDerivedCompIso Γ
    (ModuleCat.restrictScalars.{u + 1} (baseRingHom A B hA X hX)) i).app F
  have e₂ := (Functor.rightDerivedIsoOfNatIso
    (F := Γ ⋙ ModuleCat.restrictScalars.{u + 1} (baseRingHom A B hA X hX)) (G := Q ⋙ E)
    (globalSectionsOverBaseIso V g) i).app F
  have h₃ : Module.Finite A (((Q ⋙ E).rightDerived i).obj F) :=
    moduleFinite_rightDerived_comp_restrictScalars (idEtaleChartBaseRingHom V)
      (bijective_baseChartRingHom_baseObject (A := A) (B := B) (hA := hA)).2 Q i F hfin
  exact Module.Finite.equiv (e₂.symm ≪≫ e₁).toLinearEquiv

end ProperFinite

end AlgebraicGeometry.Space

end
