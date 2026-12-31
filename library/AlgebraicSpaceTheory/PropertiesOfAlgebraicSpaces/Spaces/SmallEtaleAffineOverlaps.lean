/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffineOverlaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineFamilyDatum
public import SchemeTheory.Descent.BigSiteColimits.AffineEssentialSurjectivity
public import SchemeTheory.Descent.BigSiteColimits.AffineLocalSpanning
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelDescent
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelSheafData
public import SchemeTheory.Descent.BigSiteColimits.AffineFppfFaithfullyFlat
public import SchemeTheory.Descent.BigSiteColimits.AffineSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.CechAmitsur
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing
public import SchemeTheory.Descent.BigSiteColimits.PresheafCokernel
public import SchemeTheory.Descent.BigSiteColimits.SheafifiedCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import SchemeTheory.Descent.BigSiteColimits.AffineDescentDatum
public import SchemeTheory.Descent.BigSiteColimits.AffineFamilyCechProjections
public import SchemeTheory.Descent.BigSiteColimits.AffineTripleOverlap

/-!
# Fibre products of affine charts and their rings

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.sectionRingEquivGamma`: the sections of the structure sheaf
  over a chart are the regular functions.
* `AlgebraicGeometry.Space.SmallEtale.tautBasisOfIsAffine`: the canonical generators of a coproduct
  of copies of the structure sheaf are a basis of its sections over an affine chart.
* `AlgebraicGeometry.Space.SmallEtale.tautBasisOfIsAffineCoeffs`: the basis `tautBasisOfIsAffine`
  over a ring isomorphic to that of the sections.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isPullback_toScheme_of_isPullback`: a cartesian square of
  charts over `V` is a cartesian square of schemes.
* `AlgebraicGeometry.Space.SmallEtale.isAffine_of_isPullback`: the fibre product of affine charts
  over an affine chart is affine.
* `AlgebraicGeometry.Space.SmallEtale.exists_affine_family_overlaps`: the double and triple fibre
  products of a family of affine charts over an affine chart exist and are affine.
* `AlgebraicGeometry.Space.SmallEtale.exists_ringEquivTensorGamma_of_isPullback`: the ring of a
  fibre product of affine charts is the tensor product of their rings.
* `AlgebraicGeometry.Space.SmallEtale.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage`: the
  product of the rings of a finite flat covering of an affine chart by affine charts is faithfully
  flat.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe z r t u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace SmallEtale

/-- The scheme of a chart over `V`. -/
local notation "Sch(" W ")" =>
  Functor.obj (BigFppfOver.toScheme B S hS)
    (Functor.obj (SmallEtale.toOver B S hS F) (Over.left W :))

/-! ### Fibre products in a slice, and affineness of the overlaps -/

/-- A cartesian square of charts over `V` is a cartesian square of schemes. -/
theorem isPullback_toScheme_of_isPullback {V : SmallEtale B S hS F} {W Y Z Pb : Over V}
    {fst : Pb ⟶ Y} {snd : Pb ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W} (h : IsPullback fst snd f g) :
    IsPullback
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map fst.left))
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map snd.left))
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map f.left))
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g.left)) :=
  ((h.map (Over.forget V)).map (SmallEtale.toOver B S hS F)).map (BigFppfOver.toScheme B S hS)

/-- The fibre product of affine charts over an affine chart is affine. -/
theorem isAffine_of_isPullback {V : SmallEtale B S hS F} {W Y Z Pb : Over V}
    {fst : Pb ⟶ Y} {snd : Pb ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W} (h : IsPullback fst snd f g)
    (hW : IsAffine Sch(W))
    (hY : IsAffine Sch(Y))
    (hZ : IsAffine Sch(Z)) :
    IsAffine Sch(Pb) := by
  have _ := hW
  have _ := hY
  have _ := hZ
  exact IsAffine.of_isIso (isPullback_toScheme_of_isPullback B S hS F h).isoPullback.hom

/-- The double and triple fibre products of a family of affine charts over an affine chart exist and
are affine. -/
theorem exists_affine_family_overlaps {V : SmallEtale B S hS F} {T : Over V}
    {ι : Type*} (Y : ι → Over V) (g : ∀ i, Y i ⟶ T)
    (hT : IsAffine Sch(T))
    (hY : ∀ i, IsAffine Sch(Y i)) :
    ∃ (Pb : ι → ι → Over V) (Pb₃ : ι → ι → ι → Over V)
      (pr₁ : ∀ i j, Pb i j ⟶ Y i) (pr₂ : ∀ i j, Pb i j ⟶ Y j) (δ : ∀ i, Y i ⟶ Pb i i)
      (q : ∀ i j k, Pb₃ i j k ⟶ Y i) (t₁₂ : ∀ i j k, Pb₃ i j k ⟶ Pb i j)
      (t₁₃ : ∀ i j k, Pb₃ i j k ⟶ Pb i k) (t₂₃ : ∀ i j k, Pb₃ i j k ⟶ Pb j k),
      (∀ i j, IsAffine Sch(Pb i j)) ∧
      (∀ i j k, IsAffine Sch(Pb₃ i j k)) ∧
      (∀ i j, IsPullback (pr₁ i j) (pr₂ i j) (g i) (g j)) ∧
      (∀ i j k, IsPullback (q i j k) (t₂₃ i j k) (g i) (pr₁ j k ≫ g j)) ∧
      (∀ i, δ i ≫ pr₁ i i = 𝟙 (Y i)) ∧ (∀ i, δ i ≫ pr₂ i i = 𝟙 (Y i)) ∧
      (∀ i j k, t₁₂ i j k ≫ pr₁ i j = q i j k) ∧
      (∀ i j k, t₁₃ i j k ≫ pr₁ i k = q i j k) ∧
      (∀ i j k, t₁₂ i j k ≫ pr₂ i j = t₂₃ i j k ≫ pr₁ j k) ∧
      (∀ i j k, t₁₃ i j k ≫ pr₂ i k = t₂₃ i j k ≫ pr₂ j k) := by
  have hpb : ∀ i j, IsPullback (pullback.fst (g i) (g j)) (pullback.snd (g i) (g j))
      (g i) (g j) := fun i j ↦ IsPullback.of_hasPullback (g i) (g j)
  have hpb₃ : ∀ i j k, IsPullback
      (pullback.fst (g i) (pullback.fst (g j) (g k) ≫ g j))
      (pullback.snd (g i) (pullback.fst (g j) (g k) ≫ g j))
      (g i) (pullback.fst (g j) (g k) ≫ g j) := fun i j k ↦ IsPullback.of_hasPullback _ _
  obtain ⟨t₁₂, t₁₃, hq₁₂, hq₁₃, hc₂, hc₃⟩ := IsPullback.exists_familyCechProjections hpb hpb₃
  choose δ hδ₁ hδ₂ using fun i ↦ (hpb i i).exists_diagonal
  have hPaff : ∀ i j, IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj (pullback (g i) (g j)).left)) := fun i j ↦
    isAffine_of_isPullback B S hS F (hpb i j) hT (hY i) (hY j)
  exact ⟨fun i j ↦ pullback (g i) (g j),
    fun i j k ↦ pullback (g i) (pullback.fst (g j) (g k) ≫ g j),
    fun i j ↦ pullback.fst (g i) (g j), fun i j ↦ pullback.snd (g i) (g j), δ,
    fun i j k ↦ pullback.fst (g i) (pullback.fst (g j) (g k) ≫ g j), t₁₂, t₁₃,
    fun i j k ↦ pullback.snd (g i) (pullback.fst (g j) (g k) ≫ g j), hPaff,
    fun i j k ↦ isAffine_of_isPullback B S hS F (hpb₃ i j k) hT (hY i) (hPaff j k),
    hpb, hpb₃, hδ₁, hδ₂, hq₁₂, hq₁₃, hc₂, hc₃⟩

/-! ### The global functions on the étale charts -/

/-- The inverse image of regular functions is compatible with composition. -/
theorem appTopGamma_comp_apply {U W Z : SmallEtale B S hS F} (f : U ⟶ W) (h : W ⟶ Z)
    (b : Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj Z), ⊤)) :
    ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map f)).appTop.hom
        (((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map h)).appTop.hom b) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map (f ≫ h))).appTop.hom b := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop
    ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map f))
    ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map h))) b).symm

/-- The inverse image of regular functions along the identity is the identity. -/
theorem appTopGamma_id_apply {U : SmallEtale B S hS F}
    (b : Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U), ⊤)) :
    ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS F).map (𝟙 U : U ⟶ U))).appTop.hom b = b := by
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp

/-- The statement of `appTopGamma_comp_apply` for a morphism equal to the composition. -/
theorem appTopGamma_comp_apply_of_eq {U W Z : SmallEtale B S hS F} (f : U ⟶ W) (h : W ⟶ Z)
    (k : U ⟶ Z) (hk : f ≫ h = k)
    (b : Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj Z), ⊤)) :
    ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map f)).appTop.hom
        (((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map h)).appTop.hom b) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map k)).appTop.hom b := by
  rw [appTopGamma_comp_apply, hk]

/-! ### The ring of sections of the structure sheaf of a slice -/

variable (hF : IsAlgebraicSpace B S hS F)

/-- The sections of the structure sheaf over a chart are the regular functions. -/
noncomputable def sectionRingEquivGamma {V : (smallEtaleRingedSite B S hS F hF).C} (W : Over V) :
    ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op W) :
        Type u) ≃+*
      Γ(Sch(W), ⊤) :=
  RingEquiv.refl _

/-! ### The rings of the overlaps as tensor products -/

/-- The ring of a fibre product of affine charts is the tensor product of their rings. -/
theorem exists_ringEquivTensorGamma_of_isPullback {V : SmallEtale B S hS F}
    {T Yi Yj Pb : Over V} {fst : Pb ⟶ Yi} {snd : Pb ⟶ Yj} {gi : Yi ⟶ T} {gj : Yj ⟶ T}
    (h : IsPullback fst snd gi gj)
    (hT : IsAffine Sch(T))
    (hYi : IsAffine Sch(Yi))
    (hYj : IsAffine Sch(Yj))
    [Algebra Γ(Sch(T), ⊤)
      Γ(Sch(Yi), ⊤)]
    [Algebra Γ(Sch(T), ⊤)
      Γ(Sch(Yj), ⊤)]
    [Algebra Γ(Sch(T), ⊤)
      Γ(Sch(Pb), ⊤)]
    [Algebra Γ(Sch(Yj), ⊤)
      Γ(Sch(Pb), ⊤)]
    (hgi : algebraMap Γ(Sch(T), ⊤)
        Γ(Sch(Yi), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map gi.left)).appTop.hom)
    (hgj : algebraMap Γ(Sch(T), ⊤)
        Γ(Sch(Yj), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map gj.left)).appTop.hom)
    (hPb : algebraMap Γ(Sch(T), ⊤)
        Γ(Sch(Pb), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map (fst ≫ gi).left)).appTop.hom)
    (hsnd : algebraMap Γ(Sch(Yj), ⊤)
        Γ(Sch(Pb), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map snd.left)).appTop.hom) :
    ∃ ψ : Γ(Sch(Yi), ⊤)
        ⊗[Γ(Sch(T), ⊤)]
        Γ(Sch(Yj), ⊤) ≃+*
        Γ(Sch(Pb), ⊤),
      (∀ b : Γ(Sch(Yi), ⊤),
        ψ (b ⊗ₜ[Γ(Sch(T), ⊤)]
            (1 : Γ(Sch(Yj), ⊤))) =
          ((BigFppfOver.toScheme B S hS).map
            ((SmallEtale.toOver B S hS F).map fst.left)).appTop.hom b) ∧
      (∀ c : Γ(Sch(Yj), ⊤),
        ψ ((1 : Γ(Sch(Yi), ⊤))
            ⊗ₜ[Γ(Sch(T), ⊤)] c) =
          algebraMap Γ(Sch(Yj), ⊤)
            Γ(Sch(Pb), ⊤) c) := by
  have _ := hT
  have _ := hYi
  have _ := hYj
  have _ : IsAffine Sch(Pb) :=
    isAffine_of_isPullback B S hS F h hT hYi hYj
  have hsq := isPullback_toScheme_of_isPullback B S hS F h
  refine (fun hu hv ↦ ⟨(algEquivTensorAppTopOfIsPullback hsq hgi hgj hu hv).toRingEquiv,
    fun b ↦ ?_, fun c ↦ ?_⟩) (fun a ↦ ?_) (fun a ↦ ?_)
  · rw [hgi, hPb]
    exact appTopGamma_comp_apply B S hS F fst.left gi.left a
  · rw [hgj, hPb, h.w]
    exact appTopGamma_comp_apply B S hS F snd.left gj.left a
  · refine (algEquivTensorAppTopOfIsPullback_tmul hsq hgi hgj _ _ b 1).trans ?_
    simp
  · refine (algEquivTensorAppTopOfIsPullback_tmul hsq hgi hgj _ _ 1 c).trans ?_
    rw [hsnd]
    simp

/-! ### Faithful flatness of the product of the rings of a covering family -/

/-- The product of the rings of a finite flat covering of an affine chart by affine charts is
faithfully flat. -/
theorem faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage {V : SmallEtale B S hS F}
    {W : Over V} {ι : Type*} [Finite ι] (Y : ι → Over V) (a : ∀ i, Y i ⟶ W)
    (hW : IsAffine Sch(W))
    (hY : ∀ i, IsAffine Sch(Y i))
    (hfppf : Presieve.ofArrows
        (fun i ↦ Sch(Y i))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map (a i).left)) ∈
      Scheme.fppfPrecoverage Sch(W))
    [∀ i, Algebra Γ(Sch(W), ⊤)
      Γ(Sch(Y i), ⊤)]
    (halg : ∀ i, algebraMap Γ(Sch(W), ⊤)
        Γ(Sch(Y i), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map (a i).left)).appTop.hom) :
    Module.FaithfullyFlat Γ(Sch(W), ⊤)
      (∀ i, Γ(Sch(Y i), ⊤)) :=
  have _ := hW
  have _ : ∀ i, IsAffine Sch(Y i) := hY
  _root_.AlgebraicGeometry.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage _ hfppf halg

/-! ### The sections of a coproduct of structure sheaves over an affine object -/

section Decomposition

variable {V : (smallEtaleRingedSite B S hS F hF).C}
  {R : Sheaf ((smallEtaleRingedSite B S hS F hF).J.over V) RingCat.{r}}
  {I : Type z} {N : SheafOfModules.{max t r} R}
  (ι : ∀ _ : I, SheafOfModules.uliftForPresentation.{u + 1, u, r, r, t}
    (SheafOfModules.unit R) ⟶ N)
  (hN : IsColimit (Cofan.mk N ι)) (W : Over V)
  (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left)))

/-- The canonical generators of a coproduct of copies of the structure sheaf are a basis of its
sections over an affine chart. -/
noncomputable def tautBasisOfIsAffine :
    Module.Basis I (R.obj.obj (op W)) (N.val.obj (op W)) :=
  SheafOfModules.tautBasis ι hN (hasFiniteSubcovering_over B S hS F W hW)

/-- The elements of `tautBasisOfIsAffine` are the canonical generators. -/
@[simp]
lemma tautBasisOfIsAffine_apply (i : I) :
    tautBasisOfIsAffine B S hS F hF ι hN W hW i = SheafOfModules.tautGen ι i (op W) :=
  SheafOfModules.tautBasis_apply ι hN _ i

variable {A : Type*} [Semiring A] [Module A (N.val.obj (op W))]
  (f : (R.obj.obj (op W) : Type r) ≃+* A)
  (hf : ∀ (c : R.obj.obj (op W)) (n : N.val.obj (op W)), f c • n = c • n)

/-- The basis `tautBasisOfIsAffine` over a ring isomorphic to that of the sections. -/
noncomputable def tautBasisOfIsAffineCoeffs : Module.Basis I A (N.val.obj (op W)) :=
  (tautBasisOfIsAffine B S hS F hF ι hN W hW).mapCoeffs f hf

/-- The elements of `tautBasisOfIsAffineCoeffs` are the canonical generators. -/
@[simp]
lemma tautBasisOfIsAffineCoeffs_apply (i : I) :
    tautBasisOfIsAffineCoeffs B S hS F hF ι hN W hW f hf i =
      SheafOfModules.tautGen ι i (op W) :=
  (Module.Basis.mapCoeffs_apply _ f hf i).trans
    (tautBasisOfIsAffine_apply B S hS F hF ι hN W hW i)

end Decomposition

end SmallEtale

end AlgebraicGeometry.Space

end
