/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/GeometricFieldChange/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; proofs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Varieties.Geometrically.Regular
public import SchemeTheory.Varieties.Geometrically.RegularNoetherian

/-!
# Characterizations of geometrically regular schemes

For a locally Noetherian scheme over a field `k`, it suffices to test geometric regularity on finite
purely inseparable field extensions of `k`, or on the rings of functions of an affine open cover.

## Main results

* `AlgebraicGeometry.geometricallyRegular_tfae`: five equivalent conditions.

## References

* [Stacks, Tag 038V]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- The base change of an affine open subset `U` of `X` to a field extension `K` of `k` is affine,
and its ring of functions is `K ⊗[k] Γ(X, U)`. -/
private theorem isAffineOpen_and_nonempty_ringEquiv_baseChange (k K : Type u) [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {U : X.Opens} (hU : IsAffineOpen U) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
    IsAffineOpen (pullback.fst f (Spec.map (ofHom (algebraMap k K))) ⁻¹ᵁ U) ∧
      Nonempty (K ⊗[k] Γ(X, U) ≃+* Γ(pullback f (Spec.map (ofHom (algebraMap k K))),
        pullback.fst f (Spec.map (ofHom (algebraMap k K))) ⁻¹ᵁ U)) := by
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  let g := Spec.map (ofHom (algebraMap k K))
  have : IsAffineHom g := inferInstance
  have : IsAffineHom (pullback.fst f g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g).flip ‹_›
  refine ⟨hU.preimage (pullback.fst f g), ⟨?_⟩⟩
  have h := (isIso_pushoutSection_iff (IsPullback.of_hasPullback f g) (US := ⊤) (UT := ⊤) (UX := U)
    (by simp) (by simp) (UY := pullback.fst f g ⁻¹ᵁ U) (by simp)).1
      (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have h' : IsPushout (ofHom (algebraMap k Γ(X, U))) (ofHom (algebraMap k K))
      ((pullback.fst f g).appLE U (pullback.fst f g ⁻¹ᵁ U) le_rfl)
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd f g).appLE ⊤ _ (by simp)) :=
    h.of_iso (Scheme.ΓSpecIso (.of k)) (.refl _) (Scheme.ΓSpecIso (.of K)) (.refl _)
      (by simp [RingHom.algebraMap_toAlgebra]) (by
        have h₀ : g.appLE ⊤ ⊤ (by simp) = g.appTop := Scheme.Hom.appLE_eq_app g
        exact (congrArg (· ≫ _) h₀).trans (Scheme.ΓSpecIso_naturality _))
      (by simp) (by simp)
  exact (Algebra.TensorProduct.comm k K Γ(X, U)).toRingEquiv.trans
    ((CommRingCat.isPushout_tensorProduct k Γ(X, U) K).isoIsPushout _ _
      h').commRingCatIsoToRingEquiv

/-- **[Stacks, Tag 038V]** For a locally Noetherian scheme over a field `k` the following are
equivalent: it is geometrically regular; its base changes to finitely generated field extensions of
`k` are regular; its base changes to finite purely inseparable field extensions of `k` are regular;
the ring of functions on every affine open subset is geometrically regular over `k`; the rings of
functions on the members of some affine open cover are geometrically regular over `k`. -/
@[stacks 038V]
theorem geometricallyRegular_tfae
    (k : Type u) [Field k] (X : Scheme.{u}) [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) :
    let geometricallyRegularSections := fun U : X.Opens ↦
      letI : Algebra k Γ(X, U) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
      Algebra.IsGeometricallyRegular k Γ(X, U)
    List.TFAE
      [ IsGeometricallyRegular f,
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [Algebra.EssFiniteType k k'],
          IsRegular
            (pullback f (Spec.map (ofHom (algebraMap k k')))),
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [Module.Finite k k']
          [IsPurelyInseparable k k'],
          IsRegular
            (pullback f (Spec.map (ofHom (algebraMap k k')))),
        ∀ U : X.affineOpens, geometricallyRegularSections U.1,
        ∃ (I : Type u) (U : I → X.affineOpens),
          (⨆ i, (U i).1) = ⊤ ∧ ∀ i, geometricallyRegularSections (U i).1 ] := by
  tfae_have 1 → 2 := fun h K _ _ _ ↦
    have := (isLocallyNoetherian_baseChange_iff k K X f).mp inferInstance
    ((isRegular_tfae (pullback f (Spec.map (ofHom (algebraMap k K))))).out 2 1 rfl rfl).mp
      ⟨this, fun z ↦ h (pullback.fst f _ z) K z rfl⟩
  tfae_have 2 → 3 := fun h K _ _ _ _ ↦ h K
  tfae_have 3 → 4 := fun h U ↦ by
    let : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    refine ⟨fun K _ _ _ ↦
      (Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
        k Γ(X, U.1)).2 (fun K' _ _ _ _ ↦ ?_) K⟩
    obtain ⟨hV, ⟨e⟩⟩ := isAffineOpen_and_nonempty_ringEquiv_baseChange k K' f U.2
    have := ((isRegular_tfae_cover (pullback f (Spec.map (ofHom (algebraMap k K'))))).out 1 2
      rfl rfl).mp (h K') ⟨_, hV⟩
    exact .of_ringEquiv e.symm
  tfae_have 4 → 5 := fun h ↦ ⟨X.affineOpens, id, iSup_affineOpens_eq_top X, h⟩
  tfae_have 5 → 1 := by
    rintro ⟨I, U, hU, h⟩ x K _ _ _ _ y -
    have hV i := isAffineOpen_and_nonempty_ringEquiv_baseChange k K f (U i).2
    let Y := pullback f (Spec.map (ofHom (algebraMap k K)))
    refine (((isRegular_tfae_cover Y).out 3 1 rfl rfl).trans
      ((isRegular_tfae Y).out 1 2 rfl rfl)).mp ⟨I, fun i ↦ ⟨_, (hV i).1⟩, ?_, fun i ↦ ?_⟩ |>.2 y
    · exact (Scheme.Hom.preimage_iSup _ _).symm.trans (congrArg _ hU)
    · let : Algebra k Γ(X, (U i).1) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U i).1 (by simp)).hom.toAlgebra
      have := h i
      exact .of_ringEquiv (hV i).2.some
  tfae_finish

end AlgebraicGeometry
