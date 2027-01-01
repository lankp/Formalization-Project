/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/PseudoCoherentIffCoherentHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentCohomologyEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullback
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence on a Noetherian algebraic space

Let `X` be a Noetherian algebraic space over a scheme `S` and `E` an object of `D_QCoh(𝒪_X)`.
For `m ∈ ℤ`, `E` is `m`-pseudo-coherent if and only if `Hⁱ(E)` is coherent for `i ≥ m` and zero
for `i ≫ 0`. In particular `E` is pseudo-coherent if and only if it lies in `D⁻_Coh(𝒪_X)`. This
is Stacks 08IK.

## Main results

All in the namespace `AlgebraicGeometry.Space`.

* `exists_approximation_of_isPseudoCoherentFrom_representedAffineDerivedSections`: on a represented
  affine algebraic space `Spec R`, an `m`-pseudo-coherent `RΓ(E)` gives a bounded complex of finite
  free modules approximating `E` above `m`.
* `isCoherent_homology_iff_isPseudoCoherentFrom`: on a Noetherian space `m`-pseudo-coherence is
  coherence of the cohomology in degrees at least `m` and a bound above ([Stacks, Tag 08IK]).
* `isPseudoCoherent_iff_isCoherent_homology`: **Stacks 08IK**, the final statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

/-- **An exact functor preserves approximations**: if `α` is an isomorphism on cohomology above `m`
and an epimorphism on `Hᵐ`, then so is its image under the derived functor of an exact functor. -/
theorem _root_.DerivedCategory.ApproximatesFrom.mapDerivedCategory {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory C} {α : K ⟶ L} {m : ℤ} (h : DerivedCategory.ApproximatesFrom α m) :
    DerivedCategory.ApproximatesFrom (F.mapDerivedCategory.map α) m :=
  ⟨fun j hj ↦ have := h.1 j hj
    (F.isIso_homologyFunctor_map_mapDerivedCategory_map_iff α j).2 (Functor.map_isIso F _),
    have := h.2
    (NatIso.epi_map_iff (F.mapDerivedCategoryHomologyIso m) α).2 (F.map_epi _)⟩

/-- An exact fully faithful functor detects approximations. -/
theorem _root_.DerivedCategory.ApproximatesFrom.of_mapDerivedCategory {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Full]
    [F.Faithful] {K L : DerivedCategory C} {α : K ⟶ L} {m : ℤ}
    (h : DerivedCategory.ApproximatesFrom (F.mapDerivedCategory.map α) m) :
    DerivedCategory.ApproximatesFrom α m :=
  ⟨fun j hj ↦ have := (F.isIso_homologyFunctor_map_mapDerivedCategory_map_iff α j).1 (h.1 j hj)
    isIso_of_fully_faithful F _,
    F.epi_of_epi_map
      ((NatIso.epi_map_iff (F.mapDerivedCategoryHomologyIso m) α).1 h.2)⟩

/-- A direct summand of a finite free sheaf of modules is a retract of a finite biproduct of copies
of the structure sheaf. -/
theorem _root_.DCAG.SheafOfModules.IsDirectSummandOfFiniteFree.isRetractOfFiniteFree {C : Type*}
    [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : SheafOfModules.{u} R} (hM : IsDirectSummandOfFiniteFree R M) :
    IsRetractOfFiniteFree (SheafOfModules.unit R) M := by
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free _ _).1 hM
  let eb : SheafOfModules.free (R := R) (ULift.{u} (Fin n)) ≅
      ⨁ fun _ : Fin n ↦ SheafOfModules.unit R :=
    (Sigma.reindex Equiv.ulift.symm
      (fun _ : ULift.{u} (Fin n) ↦ SheafOfModules.unit R)).symm ≪≫ (biproduct.isoCoproduct _).symm
  exact ⟨n, i ≫ eb.hom, eb.inv ≫ r, by rw [Category.assoc, Iso.hom_inv_id_assoc, hir]⟩

section Affine

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- **An `m`-pseudo-coherent `RΓ(E)` approximates `E` above `m`.** Let `U = Spec R` be affine and
`E ∈ D_QCoh(𝒪_U)`. If `RΓ(E)` is an `m`-pseudo-coherent object of `D(R)`, there are a bounded
complex `P` of retracts of finite free `𝒪_U`-modules and a map `P ⟶ E` inducing isomorphisms on `Hʲ`
for `j > m` and a surjection on `Hᵐ`. -/
theorem exists_approximation_of_isPseudoCoherentFrom_representedAffineDerivedSections
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E) (m : ℤ)
    (hM : DCAG.PseudoCoherence.IsPseudoCoherentFrom
      ((representedAffineDerivedSections B S hS U).obj E) m) :
    ∃ P : CochainComplex (Modules.{u, u} B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)) ℤ,
      (∀ j, IsRetractOfFiniteFree (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O))
          (P.X j)) ∧
      (∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b) ∧
      ∃ φ : (DerivedCategory.Q).obj P ⟶ E,
        (∀ j : ℤ, m < j → IsIso ((DerivedCategory.homologyFunctor _ j).map φ)) ∧
        Epi ((DerivedCategory.homologyFunctor _ m).map φ) := by
  obtain ⟨N, hN, α, hiso, hepi⟩ := hM
  obtain ⟨a, ha⟩ := hN.lowerBound
  obtain ⟨b, hb⟩ := hN.upperBound
  have hSP := isStrictlyPerfect_representedAffineAssociated_mapHomologicalComplex B S hS U N a b
    ha hb (fun j ↦ (hN.finiteFree j).1)
    (fun j ↦ have := (hN.finiteFree j).2; Module.Projective.of_free)
  let Φ₀ := representedAffineAssociated B S hS U
  let P := (Φ₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj N
  have hc := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE
  have hφ := (DerivedCategory.approximatesFrom_iso_comp_iff
      (Φ₀.mapDerivedCategoryFactors.app N).symm _ m).2
    (DerivedCategory.ApproximatesFrom.comp_iso _
      (asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)) m
      (DerivedCategory.ApproximatesFrom.mapDerivedCategory Φ₀ (α := α) ⟨hiso, hepi⟩))
  exact ⟨P, fun j ↦
      DCAG.SheafOfModules.IsDirectSummandOfFiniteFree.isRetractOfFiniteFree
        (hSP.termDirectSummand j),
    exists_isStrictlyGE_isStrictlyLE_of_isStrictlyPerfect B S hS U P hSP, _, hφ.1, hφ.2⟩

end Affine

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Finiteness of the cohomology of `RΓ(U, E)`** for `U` affine and `E ∈ D_QCoh(𝒪_U)`: if the
sections of `Hⁱ(E)` over the final étale chart are finite, then so is `Hⁱ(RΓ(U, E))`. -/
theorem moduleFinite_homology_representedAffineDerivedSections_of_iso (U : BigFppfOver B S hS)
    [hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E) (i : ℤ)
    {N : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)}
    (e : (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) i).obj E ≅ N)
    (hN : Module.Finite (chartRing B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
      (idEtaleChart B S hS U)) (N.val.obj (op (idEtaleChart B S hS U)))) :
    Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
        i).obj ((representedAffineDerivedSections B S hS U).obj E)) := by
  have hNT := (Module.Finite.equiv_iff ((PresheafOfModules.evaluation _ (op (idEtaleChart B S hS U))
    ).mapIso ((SheafOfModules.forget _).mapIso e)).toLinearEquiv.symm).1 hN
  have := moduleFinite_representedAffineSections B S hS U _ (hE i) _
    (isTerminalIdEtaleChart B S hS U) hU hNT
  exact Module.Finite.equiv
    (representedAffineDerivedSectionsHomologyIso B S hS U E hE i).toLinearEquiv.symm

/-- **The sections over an affine chart of an object of `D_QCoh` with coherent cohomology.** Let `X`
be locally Noetherian, `E ∈ D_QCoh(𝒪_X)` with coherent cohomology in degrees `≥ m`, vanishing in
degrees `> b`, and `p : W ⟶ X` an affine étale chart, `W = Spec R`. Then `RΓ(W, Lp^*E)` is an
`m`-pseudo-coherent object of `D(R)`. -/
theorem isPseudoCoherentFrom_representedAffineDerivedSections_chart (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) E)
    (m : ℤ)
    (hcoh : ∀ i : ℤ, m ≤ i → IsCoherent B S hS X.1 X.2
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E))
    (b : ℤ) (hb : ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E))
    (W : SmallEtale B S hS X.1) (hW : IsAffineChart B S hS X.1 W) :
    haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W)) :=
      hW
    DCAG.PseudoCoherence.IsPseudoCoherentFrom
      ((representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj W)).obj
        ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X W)).obj E)) m := by
  let U₀ := (SmallEtale.toOver B S hS X.1).obj W
  have hWa : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀) := hW
  let p := chartToSpace B S hS X W
  have hp := isEtale_chartToSpace B S hS X W
  let L := smallEtaleDerivedModulePullback B S hS p
  have hLE : QcohDerived B S hS ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩ (L.obj E) :=
    derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ p E hE
  have hnoeth : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) := by
    have := isLocallyNoetherian_chart B S hS hN W
    exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  -- the cohomology of the restriction is the restriction of the cohomology
  let eH (i : ℤ) : (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS (yoneda.obj U₀)
      (isAlgebraicSpace_yoneda B S hS U₀)) i).obj (L.obj E) ≅
      (etaleModulePullback.{u, u} B S hS p hp).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E) :=
    smallEtaleDerivedModulePullbackHomologyIsoOfIsEtale p hp E i ≪≫
      (modulePullbackIsoEtaleModulePullback B S hS p hp).app _
  let RΓ := representedAffineDerivedSections B S hS U₀
  have hfin : ∀ i : ℤ, m ≤ i → Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)
      ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)) i).obj (RΓ.obj (L.obj E))) :=
    fun i hi ↦ moduleFinite_homology_representedAffineDerivedSections_of_iso U₀ (L.obj E) hLE i
      (eH i) (moduleFinite_sections_of_isCoherent B S hS X.1 X.2 _ (hcoh i hi) (V := W) hWa)
  have hzero : ∀ i : ℤ, b < i → IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)) i).obj (RΓ.obj (L.obj E))) :=
    fun i hi ↦ ((representedAffineSections B S hS U₀).map_isZero
      (((etaleModulePullback.{u, u} B S hS p hp).map_isZero (hb i hi)).of_iso (eH i))).of_iso
      (representedAffineDerivedSectionsHomologyIso B S hS U₀ (L.obj E) hLE i)
  exact (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    (RΓ.obj (L.obj E)) m Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤)).1.2 ⟨⟨b, hzero⟩, hfin⟩

/-- **Stacks 08IK.** Let `S` be a scheme, `X` a Noetherian algebraic space over `S` and `E` an
object of `D_QCoh(𝒪_X)`. For `m ∈ ℤ` the following are equivalent:
1. `Hⁱ(E)` is coherent for `i ≥ m` and zero for `i ≫ 0`, and
2. `E` is `m`-pseudo-coherent. -/
@[stacks 08IK]
theorem isCoherent_homology_iff_isPseudoCoherentFrom
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (m : ℤ) :
    ((∀ i : ℤ, m ≤ i → IsCoherent B S hS X.1 X.2
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E.obj)) ∧
      ∃ b : ℤ, ∀ i : ℤ, b < i →
        IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E.obj)) ↔
      (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E.obj m :=
  ⟨fun h ↦ isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove B S hS X.1 X.2
      hX.2.2 E.obj m (fun i hi ↦ (h.1 i hi).toIsCoherentOnSite) h.2,
    fun h ↦ ⟨fun i hi ↦
      { toIsQuasicoherentOnSite := E.property i
        toIsCoherentOnSite := isCoherentOnSite_homology_of_isPseudoCoherentFrom_of_isNoetherian
          B S hS X.1 X.2 hX E.obj m i h hi (E.property i) },
      exists_isZero_homology_of_isPseudoCoherentFrom B S hS X hX.1 E.obj m h⟩⟩

/-- **Stacks 08IK, the final statement.** Let `X` be a Noetherian algebraic space over `S`. An
object `E` of `D_QCoh(𝒪_X)` is pseudo-coherent if and only if it lies in `D⁻_Coh(𝒪_X)`: its
cohomology sheaves are coherent and vanish in all sufficiently large degrees. -/
@[stacks 08IK "pseudo-coherent objects of D_QCoh are those of D⁻_Coh"]
theorem isPseudoCoherent_iff_isCoherent_homology
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj ↔
      (∃ b : ℤ, ∀ i : ℤ, b < i →
          IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E.obj)) ∧
        ∀ i : ℤ, IsCoherent B S hS X.1 X.2
          ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E.obj) :=
  (isPseudoCoherent_iff_of_isNoetherian B S hS X.1 X.2 hX E.obj E.property).trans
    (and_congr_right fun _ ↦ forall_congr' fun i ↦
      ⟨fun h ↦ { toIsQuasicoherentOnSite := E.property i, toIsCoherentOnSite := h },
        fun h ↦ h.toIsCoherentOnSite⟩)

end AlgebraicGeometry.Space

end
