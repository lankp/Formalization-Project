/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentThree/TorIndependenceBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.RingTheory.Localization.Saturation
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.CommutativeAlgebra.Tor.TorOneBaseChange
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceTransitivity
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
import Preliminaries.MoreOnAlgebra.Tor.Flat
import all Preliminaries.MoreOnAlgebra.Tor.IndependenceTransitivity

/-!
# Tor independence after a flat base change

## Main results

* `AlgebraicGeometry.TorIndependent.of_comp_of_isPullback`: for `U ⟶ V ⟶ W` and `V' = V ×_W W'`, if
  `V` and `W'`, and `U` and `W'`, are Tor independent over `W`, then `U` and `V'` are over `V`.
* `AlgebraicGeometry.torIndependent_pullback_product_of_flat`: let `Z' ⟶ X' ⟶ S'` and `Z' ⟶ Y' ⟶ S'`
  agree, with `Y' ⟶ S'` and `Z' ⟶ X'` flat.  For `S ⟶ S'`, the fibre product of the base changes of
  `X'` and `Y'` to `S` is Tor independent from `Z'` over `X' ×_{S'} Y'`.

## References

* [Stacks Project, Tag 0CTA](https://stacks.math.columbia.edu/tag/0CTA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open scoped TensorProduct

universe u

namespace RingTheory.TorIndependence

/-- Let `B` and `C` be Tor independent over `R`, and `A` a `B`-algebra.  If `A` and `C` are Tor
independent over `R`, then `A` and `B ⊗ C` are Tor independent over `B`. -/
theorem torIndependent_tensorProduct_of_torIndependent {R B A C : Type u} [CommRing R]
    [CommRing B] [CommRing A] [CommRing C] [Algebra R B] [Algebra B A] [Algebra R A]
    [IsScalarTower R B A] [Algebra R C]
    (h₁ : TorIndependent R B C) (h₂ : TorIndependent R A C) :
    TorIndependent B A (B ⊗[R] C) := by
  rw [torIndependent_iff_isZero_tor] at h₁ h₂ ⊢
  intro n hn
  let P := projectiveResolution (ModuleCat.of R C)
  let Q := baseChangeProjectiveResolution (B := B) P h₁
  let TB := (tensoringLeft (ModuleCat.{u} B)).obj (ModuleCat.of B A)
  let TR := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R A)
  let G := ModuleCat.restrictScalars.{u} (algebraMap R B)
  have hP : ((TR.mapHomologicalComplex _).obj P.complex).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact IsZero.of_iso (h₂ n hn) (P.isoLeftDerivedObj TR n).symm
  let e : (G.mapHomologicalComplex _).obj ((TB.mapHomologicalComplex _).obj Q.complex) ≅
      (TR.mapHomologicalComplex _).obj P.complex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ (baseChangeTensorRestrictScalarsIso (A := A) (B := B)).app (P.complex.X k))
      (fun i j _ ↦ ((baseChangeTensorRestrictScalarsIso (A := A) (B := B)).hom.naturality
        (P.complex.d i j)).symm)
  have hQ : ((TB.mapHomologicalComplex _).obj Q.complex).ExactAt n := by
    have hG := hP.of_iso e.symm
    rw [HomologicalComplex.exactAt_iff] at hG ⊢
    exact (ShortComplex.exact_map_iff_of_faithful _ G).mp hG
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hQ
  exact IsZero.of_iso hQ (Q.isoLeftDerivedObj TB n)

end RingTheory.TorIndependence

namespace AlgebraicGeometry

open RingTheory.TorIndependence

section Composition

variable {U V W W' V' : Scheme.{u}} {p : U ⟶ V} {q : V ⟶ W} {s : W' ⟶ W} {π₁ : V' ⟶ V}
  {π₂ : V' ⟶ W'}

/-- Let `V' = V ×_W W'`, and let `W₀`, `V₀` and `W₀'` be affine opens of `W`, `V` and `W'`, the last
two over `W₀`.  Then the ring of sections of `V'` over the preimage of `V₀` and `W₀'` is
`Γ(V, V₀) ⊗ Γ(W', W₀')` over `Γ(W, W₀)`. -/
private theorem exists_ringEquiv_tensorProduct_of_isPullback (sq : IsPullback π₁ π₂ q s)
    {W₀ : W.Opens} {V₀ : V.Opens} {W₀' : W'.Opens} (hW₀ : IsAffineOpen W₀)
    (hV₀ : IsAffineOpen V₀) (hW₀' : IsAffineOpen W₀') (hV : V₀ ≤ q ⁻¹ᵁ W₀)
    (hW' : W₀' ≤ s ⁻¹ᵁ W₀) :
    letI := (q.appLE W₀ V₀ hV).hom.toAlgebra
    letI := (s.appLE W₀ W₀' hW').hom.toAlgebra
    ∃ e : Γ(V', π₁ ⁻¹ᵁ V₀ ⊓ π₂ ⁻¹ᵁ W₀') ≃+* Γ(V, V₀) ⊗[Γ(W, W₀)] Γ(W', W₀'),
      ∀ r, e ((π₁.appLE V₀ (π₁ ⁻¹ᵁ V₀ ⊓ π₂ ⁻¹ᵁ W₀') inf_le_left).hom r) =
        algebraMap Γ(V, V₀) (Γ(V, V₀) ⊗[Γ(W, W₀)] Γ(W', W₀')) r := by
  let _ := (q.appLE W₀ V₀ hV).hom.toAlgebra
  let _ := (s.appLE W₀ W₀' hW').hom.toAlgebra
  have hpush := (isIso_pushoutSection_iff sq hW' hV
    (rfl : π₁ ⁻¹ᵁ V₀ ⊓ π₂ ⁻¹ᵁ W₀' = _)).mp
      (isIso_pushoutSection_of_isAffineOpen sq hW' hV rfl hW₀ hW₀' hV₀)
  have ht := CommRingCat.isPushout_tensorProduct Γ(W, W₀) Γ(V, V₀) Γ(W', W₀')
  exact ⟨(ht.isoIsPushout _ _ hpush).symm.commRingCatIsoToRingEquiv,
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (ht.inl_isoIsPushout_inv _ _ hpush))⟩

/-- `TorIndependent.of_comp_of_isPullback` for the rings of sections over affine opens. -/
private theorem torIndependent_appLE_of_isPullback (sq : IsPullback π₁ π₂ q s)
    (hqs : TorIndependent q s) (hpqs : TorIndependent (p ≫ q) s) {W₀ : W.Opens} {V₀ : V.Opens}
    {U₀ : U.Opens} {W₀' : W'.Opens} (hW₀ : IsAffineOpen W₀) (hV₀ : IsAffineOpen V₀)
    (hU₀ : IsAffineOpen U₀) (hW₀' : IsAffineOpen W₀') (hV : V₀ ≤ q ⁻¹ᵁ W₀) (hU : U₀ ≤ p ⁻¹ᵁ V₀)
    (hW' : W₀' ≤ s ⁻¹ᵁ W₀) :
    letI := (p.appLE V₀ U₀ hU).hom.toAlgebra
    letI := (π₁.appLE V₀ (π₁ ⁻¹ᵁ V₀ ⊓ π₂ ⁻¹ᵁ W₀') inf_le_left).hom.toAlgebra
    Algebra.TorIndependent Γ(V, V₀) Γ(U, U₀) Γ(V', π₁ ⁻¹ᵁ V₀ ⊓ π₂ ⁻¹ᵁ W₀') := by
  have hUW : U₀ ≤ (p ≫ q) ⁻¹ᵁ W₀ := hU.trans (p.preimage_mono hV)
  let _ : Algebra Γ(W, W₀) Γ(V, V₀) := (q.appLE W₀ V₀ hV).hom.toAlgebra
  let _ : Algebra Γ(V, V₀) Γ(U, U₀) := (p.appLE V₀ U₀ hU).hom.toAlgebra
  let _ : Algebra Γ(W, W₀) Γ(U, U₀) := ((p ≫ q).appLE W₀ U₀ hUW).hom.toAlgebra
  let _ : Algebra Γ(W, W₀) Γ(W', W₀') := (s.appLE W₀ W₀' hW').hom.toAlgebra
  let _ := (π₁.appLE V₀ (π₁ ⁻¹ᵁ V₀ ⊓ π₂ ⁻¹ᵁ W₀') inf_le_left).hom.toAlgebra
  have : IsScalarTower Γ(W, W₀) Γ(V, V₀) Γ(U, U₀) := IsScalarTower.of_algebraMap_eq' <|
    (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_comp_appLE p q W₀ V₀ U₀ hV hU)).symm
  obtain ⟨e, he⟩ := exists_ringEquiv_tensorProduct_of_isPullback sq hW₀ hV₀ hW₀' hV hW'
  have t₁ := ((torIndependent_tfae q s).out 1 2).mp hqs
  have t₂ := ((torIndependent_tfae (p ≫ q) s).out 1 2).mp hpqs
  have h₁ := (torIndependent_iff_isZero_tor _ _ _).mpr (t₁ V₀ hV₀ W₀' hW₀' W₀ hW₀ hV hW')
  have h₂ := (torIndependent_iff_isZero_tor _ _ _).mpr (t₂ U₀ hU₀ W₀' hW₀' W₀ hW₀ hUW hW')
  exact (torIndependent_iff_isZero_tor _ _ _).mp <|
    (torIndependent_congr _ _ _ _ _ _ (.refl _) (.refl _) e (fun _ ↦ rfl) he).mpr
      (torIndependent_tensorProduct_of_torIndependent h₁ h₂)

/-- An open of a scheme is the union of the affine opens it contains. -/
private theorem iSup_affineOpens_le {X : Scheme.{u}} (O : X.Opens) :
    ⨆ k : {k : X.affineOpens // (k : X.Opens) ≤ O}, (k.1 : X.Opens) = O := by
  refine le_antisymm (iSup_le fun k ↦ k.2) fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx O.2
  exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVO⟩, hxV⟩

/-- Let `U ⟶ V ⟶ W` and `W' ⟶ W` be morphisms of schemes and `V' = V ×_W W'`.  If `V` and `W'`, and
`U` and `W'`, are Tor independent over `W`, then `U` and `V'` are Tor independent over `V`. -/
theorem TorIndependent.of_comp_of_isPullback (sq : IsPullback π₁ π₂ q s)
    (hqs : TorIndependent q s) (hpqs : TorIndependent (p ≫ q) s) : TorIndependent p π₁ := by
  have t := (torIndependent_tfae p π₁).out 1 3
  refine t.mpr ⟨{V₀ : V.affineOpens // ∃ W₀ : W.affineOpens, (V₀ : V.Opens) ≤ q ⁻¹ᵁ W₀},
    fun i ↦ i.1, ?_, fun i ↦ i.1.2, fun i ↦ ?_⟩
  · refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW, -⟩ :=
      W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q x)) isOpen_univ
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_le (q ⁻¹ᵁ W₀)).ge hxW)
    exact Opens.mem_iSup.mpr ⟨⟨k.1, ⟨W₀, hW₀⟩, k.2⟩, hk⟩
  · obtain ⟨V₀, W₀, hV⟩ := i
    refine ⟨{U₀ : U.affineOpens // (U₀ : U.Opens) ≤ p ⁻¹ᵁ V₀}, fun j ↦ j.1, iSup_affineOpens_le _,
      fun j ↦ j.1.2, {k : W'.affineOpens // (k : W'.Opens) ≤ s ⁻¹ᵁ W₀},
      fun k ↦ π₁ ⁻¹ᵁ V₀ ⊓ π₂ ⁻¹ᵁ k.1, ?_, fun k ↦ ?_, fun j k ↦
        torIndependent_appLE_of_isPullback sq hqs hpqs W₀.2 V₀.2 j.1.2 k.1.2 hV j.2 k.2⟩
    · rw [← inf_iSup_eq, ← Scheme.Hom.preimage_iSup, iSup_affineOpens_le, inf_eq_left,
        ← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage]
      exact π₁.preimage_mono hV
    · have : IsAffine W₀ := W₀.2
      have : IsAffine V₀ := V₀.2
      have : IsAffine k.1 := k.1.2
      exact .of_isIso (Scheme.Hom.isPullback_resLE sq k.2 hV rfl).isoPullback.hom

end Composition

/-- Let `Z' ⟶ X' ⟶ S'` and `Z' ⟶ Y' ⟶ S'` agree, with `Y' ⟶ S'` and `Z' ⟶ X'` flat.  For `S ⟶ S'`,
the fibre product of the base changes of `X'` and `Y'` to `S` is Tor independent from `Z'` over `X'
×_{S'} Y'`. -/
@[stacks 0CTA]
theorem torIndependent_pullback_product_of_flat
    {S S' X' Y' Z' : Scheme.{u}}
    (s : S ⟶ S') (x : X' ⟶ S') (y : Y' ⟶ S')
    (zx : Z' ⟶ X') (zy : Z' ⟶ Y') (hz : zx ≫ x = zy ≫ y)
    [Flat y] [Flat zx] :
    let _X := pullback x s
    let _Y := pullback y s
    let P := pullback (pullback.snd x s) (pullback.snd y s)
    let P' := pullback x y
    let pToP' : P ⟶ P' :=
      pullback.lift
        (pullback.fst (pullback.snd x s) (pullback.snd y s) ≫ pullback.fst x s)
        (pullback.snd (pullback.snd x s) (pullback.snd y s) ≫ pullback.fst y s)
        (by rw [Category.assoc, Category.assoc, pullback.condition (f := x),
          pullback.condition (f := y), pullback.condition_assoc])
    let zToP' : Z' ⟶ P' := pullback.lift zx zy hz
    TorIndependent pToP' zToP' := by
  intro _ _ P P' pToP' zToP'
  have sq : IsPullback pToP' (pullback.fst (pullback.snd x s) (pullback.snd y s))
      (pullback.fst x y) (pullback.fst x s) := by
    refine .of_right (h₁₂ := pullback.snd x y) (h₂₂ := x) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback x y).flip
    rw [pullback.lift_snd, pullback.condition]
    exact (IsPullback.of_hasPullback (pullback.snd x s) (pullback.snd y s)).flip.paste_horiz
      (IsPullback.of_hasPullback y s)
  refine (TorIndependent.of_comp_of_isPullback sq (torIndependent_of_flat_left _ _) ?_).symm
  rw [pullback.lift_fst]
  exact torIndependent_of_flat_left _ _

end AlgebraicGeometry
