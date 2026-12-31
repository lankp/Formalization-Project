/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSectionProduct/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.PropertiesOfSchemes.SectionTensorFormula.GermSpan
public import SchemeTheory.PropertiesOfSchemes.TensorSectionNonvanishing.Basic

/-!
# The nonvanishing locus of a product of sections of two modules

Let `F` and `G` be modules on a scheme `X`.

## Main results

* `DCAG.TensorSectionProduct.exists_smul_germ_tensorSection`: the product of generating sections of
  `F` and `G` generates the stalks of `F ⊗ G`.
* `DCAG.TensorSectionProduct.germ_tensorSection_notMem_maximalSmul_iff`: for `F` and `G` invertible,
  a product of sections over an open vanishes at a point if and only if one of the factors does.
* `DCAG.TensorSectionProduct.nonvanishingLocus_tensorSection`: `X_{m ⊗ n} = X_m ∩ X_n`.

## Implementation notes

`M.presheaf` and `M.val.presheaf` are equal by definition, but not reducibly; some lemmas are
therefore stated for the first and follow from those for the second.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public noncomputable section

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

open CategoryTheory Category AlgebraicGeometry Opposite MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme (ringCatIsSheaf)
open DCAG.Ample DCAG.ModuleStalk DCAG.SectionProduct
open DCAG.SheafOfModules.TensorSheafification
open DCAG.SectionTensorFormula

universe u

namespace DCAG.TensorSectionProduct

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}}

/-- Restriction along a composite of inclusions of opens. -/
theorem map_map {M : X.Modules} {A B C : X.Opens} (i : A ⟶ B) (j : B ⟶ C) (u : Γ(M, C)) :
    M.presheaf.map i.op (M.presheaf.map j.op u) = M.presheaf.map (i ≫ j).op u :=
  congr(($((M.presheaf.map_comp j.op i.op).symm)).hom u)

section Surjective

variable (F G : X.Modules)

/-- The morphism `DCAG.SectionTensorFormula.toTensorSection` for a scheme. It is an abbreviation, so
that `rw` sees this morphism. -/
abbrev toTensorSectionX :=
  DCAG.SectionTensorFormula.toTensorSection X.presheaf (ringCatIsSheaf X) F G

end Surjective

section Generation

variable {F G : X.Modules}

/-- The map on stalks of a morphism to `M.val` sends the germ of `t` to the germ of its image, for
`M.presheaf`. -/
theorem pstalkHom_germ {P : PresheafOfModulesOfCommRing.{u} X.presheaf} {M : X.Modules}
    (φ : P ⟶ M.val) (U : X.Opens) (x : X) (hx : x ∈ U) (t : P.obj (op U)) :
    pstalkHom φ x (pgerm P U x hx t) =
      (M.presheaf.germ U x hx).hom (φ.app (op U) t) :=
  pstalkHom_pgerm φ x U hx t

/-- The morphism `F.val ⊗ G.val ⟶ (F ⊗ G).val` is surjective on stalks, for `(F ⊗ G).presheaf`. -/
theorem exists_pstalkHom_eq (x : X)
    (w : TopCat.Presheaf.stalk (C := Ab.{u}) (F ⊗ G : X.Modules).presheaf x) :
    ∃ v, pstalkHom (toTensorSectionX F G) x v = w :=
  DCAG.SectionTensorFormula.surjective_pstalkHom_toTensorSection F G x w

/-- If `eF` and `eG` generate `F` and `G` over the opens inside `W`, then the germ at a point of `W`
of a product of sections over `U` is a multiple of that of the product of `eF` and `eG`. -/
private theorem exists_germ_tensorSection_eq_smul {W : X.Opens} (eF : Γ(F, W)) (eG : Γ(G, W))
    (hF : ∀ (U : X.Opens) (i : U ⟶ W) (u : Γ(F, U)),
      ∃ r : Γ(X, U), u = r • F.presheaf.map i.op eF)
    (hG : ∀ (U : X.Opens) (i : U ⟶ W) (u : Γ(G, U)),
      ∃ r : Γ(X, U), u = r • G.presheaf.map i.op eG)
    {x : X} (hx : x ∈ W) {U : X.Opens} (hxU : x ∈ U) (m : Γ(F, U)) (n : Γ(G, U)) :
    ∃ r : X.presheaf.stalk x, ((F ⊗ G : X.Modules).presheaf.germ U x hxU).hom
        (DCAG.SectionTensorFormula.tensorSection F G m n) =
      r • ((F ⊗ G : X.Modules).presheaf.germ W x hx).hom
        (DCAG.SectionTensorFormula.tensorSection F G eF eG) := by
  have hxU' : x ∈ W ⊓ U := ⟨hx, hxU⟩
  obtain ⟨r, hr⟩ := hF (W ⊓ U) (homOfLE inf_le_left)
    (F.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op m)
  obtain ⟨r', hr'⟩ := hG (W ⊓ U) (homOfLE inf_le_left)
    (G.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op n)
  refine ⟨(X.presheaf.germ (W ⊓ U) x hxU').hom (r * r'), ?_⟩
  rw [← TopCat.Presheaf.germ_res_apply (C := Ab.{u}) (F ⊗ G : X.Modules).presheaf
      (homOfLE (inf_le_right : W ⊓ U ≤ U)) x hxU',
    DCAG.SectionTensorFormula.map_tensorSection F G (homOfLE (inf_le_right : W ⊓ U ≤ U)) m n,
    hr, hr', DCAG.SectionTensorFormula.tensorSection_smul_left,
    DCAG.SectionTensorFormula.tensorSection_smul_right, smul_smul,
    ← DCAG.SectionTensorFormula.map_tensorSection F G (homOfLE (inf_le_left : W ⊓ U ≤ W)) eF eG,
    DCAG.ModuleStalk.germ_smul,
    TopCat.Presheaf.germ_res_apply (C := Ab.{u}) (F ⊗ G : X.Modules).presheaf
      (homOfLE (inf_le_left : W ⊓ U ≤ W)) x hxU']

/-- If `eF` and `eG` generate `F` and `G` over the opens inside `W`, then the germ of their product
generates the stalk of `F ⊗ G` at every point of `W`. -/
theorem exists_smul_germ_tensorSection {W : X.Opens} (eF : Γ(F, W)) (eG : Γ(G, W))
    (hF : ∀ (U : X.Opens) (i : U ⟶ W) (u : Γ(F, U)),
      ∃ r : Γ(X, U), u = r • F.presheaf.map i.op eF)
    (hG : ∀ (U : X.Opens) (i : U ⟶ W) (u : Γ(G, U)),
      ∃ r : Γ(X, U), u = r • G.presheaf.map i.op eG)
    {x : X} (hx : x ∈ W)
    (w : TopCat.Presheaf.stalk (C := Ab.{u}) (F ⊗ G : X.Modules).presheaf x) :
    ∃ r : X.presheaf.stalk x, w = r •
      (((F ⊗ G : X.Modules).presheaf.germ W x hx).hom
        (DCAG.SectionTensorFormula.tensorSection F G eF eG)) := by
  have main : ∀ (U : X.Opens) (hxU : x ∈ U) ξ,
      ∃ r : X.presheaf.stalk x,
        ((F ⊗ G : X.Modules).presheaf.germ U x hxU).hom
            ((toTensorSectionX F G).app (op U) ξ) =
          r • ((F ⊗ G : X.Modules).presheaf.germ W x hx).hom
            (DCAG.SectionTensorFormula.tensorSection F G eF eG) := by
    intro U hxU ξ
    induction ξ using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨r', hr'⟩ := hb
      refine ⟨r + r', ?_⟩
      rw [add_smul, ← hr, ← hr']
      exact (congrArg ((F ⊗ G : X.Modules).presheaf.germ U x hxU).hom
          (map_add (ConcreteCategory.hom ((toTensorSectionX F G).app (op U))) a b)).trans
        (map_add ((F ⊗ G : X.Modules).presheaf.germ U x hxU).hom _ _)
    | tmul m n => exact exists_germ_tensorSection_eq_smul eF eG hF hG hx hxU m n
  obtain ⟨v, hv⟩ := exists_pstalkHom_eq (F := F) (G := G) x w
  obtain ⟨U, hxU, ξ, rfl⟩ := exists_pgerm_eq _ v
  obtain ⟨r, hr⟩ := main U hxU ξ
  exact ⟨r, hv.symm.trans ((pstalkHom_germ (toTensorSectionX F G) U x hxU ξ).trans hr)⟩

end Generation

section Product

variable {F G : X.Modules}

/-- Over an open inside a trivializing open, every section is a multiple of the restriction of the
basis section. -/
theorem exists_smul_res_basis {M : X.Modules} {V W : X.Opens}
    (t : DCAG.SheafDescent.Trivialization X.presheaf M.val V) (h : W ⟶ V)
    (U : X.Opens) (i : U ⟶ W) (u : Γ(M, U)) :
    ∃ r : Γ(X, U), u = r •
      M.presheaf.map i.op (M.presheaf.map h.op (DCAG.NonvanishingOpen.basis t)) := by
  refine ⟨DCAG.NonvanishingOpen.triv t (i ≫ h) u, ?_⟩
  rw [map_map]
  exact eq_triv_smul_res_basis t (i ≫ h) u

/-- If `z` does not lie in `𝔪_x · M_x`, then `a • z` does not if and only if `a` is a unit. -/
theorem smul_notMem_maximalSmul_iff {M : X.Modules} {x : X} (a : X.presheaf.stalk x)
    {z : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x} (hz : z ∉ maximalSmul M x) :
    a • z ∉ maximalSmul M x ↔ IsUnit a := by
  rw [smul_mem_maximalSmul_iff a z]
  tauto

/-- The basis section of a trivialization vanishes at no point. -/
private theorem germ_res_basis_notMem_maximalSmul {M : X.Modules} {V W : X.Opens}
    (t : DCAG.SheafDescent.Trivialization X.presheaf M.val V) (i : W ⟶ V) {x : X}
    (hxW : x ∈ W) :
    (M.presheaf.germ W x hxW).hom (M.presheaf.map i.op (DCAG.NonvanishingOpen.basis t)) ∉
      maximalSmul M x := by
  rw [TopCat.Presheaf.germ_res_apply (C := Ab.{u}) M.presheaf i x hxW]
  exact DCAG.NonvanishingOpen.notMem_maximalSmul_germ_basis t (leOfHom i hxW)

/-- Over an open that trivializes `F` and `G`, a product of sections does not vanish at a point if
and only if neither factor does. -/
theorem germ_tensorSection_notMem_maximalSmul_iff_of_triv [IsInvertibleModule X F]
    [IsInvertibleModule X G] {V₁ V₂ W : X.Opens}
    (tF : DCAG.SheafDescent.Trivialization X.presheaf F.val V₁)
    (tG : DCAG.SheafDescent.Trivialization X.presheaf G.val V₂)
    (i₁ : W ⟶ V₁) (i₂ : W ⟶ V₂) {x : X} (hxW : x ∈ W) (m : Γ(F, W)) (n : Γ(G, W)) :
    ((F ⊗ G : X.Modules).presheaf.germ W x hxW).hom
          (DCAG.SectionTensorFormula.tensorSection F G m n) ∉
        maximalSmul (F ⊗ G : X.Modules) x ↔
      ((F.presheaf.germ W x hxW).hom m ∉ maximalSmul F x ∧
        (G.presheaf.germ W x hxW).hom n ∉ maximalSmul G x) := by
  have : IsInvertibleModule X (F ⊗ G : X.Modules) :=
    AlgebraicGeometry.SheafOfModules.isInvertible_tensor X.presheaf (ringCatIsSheaf X) F G
  have hz : ((F ⊗ G : X.Modules).presheaf.germ W x hxW).hom
      (DCAG.SectionTensorFormula.tensorSection F G
        (F.presheaf.map i₁.op (DCAG.NonvanishingOpen.basis tF))
        (G.presheaf.map i₂.op (DCAG.NonvanishingOpen.basis tG))) ∉
      maximalSmul (F ⊗ G : X.Modules) x :=
    notMem_maximalSmul_of_generates (F ⊗ G : X.Modules) x
      (fun w ↦ exists_smul_germ_tensorSection _ _ (exists_smul_res_basis tF i₁)
        (exists_smul_res_basis tG i₂) hxW w)
  rw [eq_triv_smul_res_basis tF i₁ m, eq_triv_smul_res_basis tG i₂ n,
    DCAG.SectionTensorFormula.tensorSection_smul_left,
    DCAG.SectionTensorFormula.tensorSection_smul_right, smul_smul,
    DCAG.ModuleStalk.germ_smul, DCAG.ModuleStalk.germ_smul, DCAG.ModuleStalk.germ_smul,
    smul_notMem_maximalSmul_iff _ hz,
    smul_notMem_maximalSmul_iff _ (germ_res_basis_notMem_maximalSmul tF i₁ hxW),
    smul_notMem_maximalSmul_iff _ (germ_res_basis_notMem_maximalSmul tG i₂ hxW), map_mul]
  exact (Commute.all _ _).isUnit_mul_iff

/-- For `F` and `G` invertible, a product of sections over an open does not vanish at a point if and
only if neither factor does. -/
theorem germ_tensorSection_notMem_maximalSmul_iff [IsInvertibleModule X F]
    [IsInvertibleModule X G] {U : X.Opens} (m : Γ(F, U)) (n : Γ(G, U)) {x : X} (hx : x ∈ U) :
    ((F ⊗ G : X.Modules).presheaf.germ U x hx).hom
          (DCAG.SectionTensorFormula.tensorSection F G m n) ∉
        maximalSmul (F ⊗ G : X.Modules) x ↔
      ((F.presheaf.germ U x hx).hom m ∉ maximalSmul F x ∧
        (G.presheaf.germ U x hx).hom n ∉ maximalSmul G x) := by
  obtain ⟨V₁, hxV₁, ⟨tF⟩⟩ := exists_trivialization_at F x
  obtain ⟨V₂, hxV₂, ⟨tG⟩⟩ := exists_trivialization_at G x
  have hxW : x ∈ U ⊓ (V₁ ⊓ V₂) := ⟨hx, hxV₁, hxV₂⟩
  have key := germ_tensorSection_notMem_maximalSmul_iff_of_triv tF tG
    (homOfLE (le_trans (inf_le_right : U ⊓ (V₁ ⊓ V₂) ≤ V₁ ⊓ V₂) inf_le_left))
    (homOfLE (le_trans (inf_le_right : U ⊓ (V₁ ⊓ V₂) ≤ V₁ ⊓ V₂) inf_le_right))
    hxW (F.presheaf.map (homOfLE (inf_le_left : U ⊓ (V₁ ⊓ V₂) ≤ U)).op m)
    (G.presheaf.map (homOfLE (inf_le_left : U ⊓ (V₁ ⊓ V₂) ≤ U)).op n)
  rwa [← DCAG.SectionTensorFormula.map_tensorSection,
    TopCat.Presheaf.germ_res_apply (C := Ab.{u}) (F ⊗ G : X.Modules).presheaf
      (homOfLE (inf_le_left : U ⊓ (V₁ ⊓ V₂) ≤ U)) x hxW,
    TopCat.Presheaf.germ_res_apply (C := Ab.{u}) F.presheaf
      (homOfLE (inf_le_left : U ⊓ (V₁ ⊓ V₂) ≤ U)) x hxW,
    TopCat.Presheaf.germ_res_apply (C := Ab.{u}) G.presheaf
      (homOfLE (inf_le_left : U ⊓ (V₁ ⊓ V₂) ≤ U)) x hxW] at key

/-- For `F` and `G` invertible, the nonvanishing locus of a product of global sections is the
intersection of those of the factors. -/
@[ega "II 4.6.13.1" "(ii)"]
theorem nonvanishingLocus_tensorSection [IsInvertibleModule X F] [IsInvertibleModule X G]
    (m : Γ(F, ⊤)) (n : Γ(G, ⊤)) :
    nonvanishingLocus (F ⊗ G : X.Modules)
        (DCAG.SectionTensorFormula.tensorSection F G m n) =
      nonvanishingLocus F m ∩ nonvanishingLocus G n := by
  ext x
  exact germ_tensorSection_notMem_maximalSmul_iff m n (TopologicalSpace.Opens.mem_top x)

/-- If a global section `τ` of `F ⊗ G` restricts on `U` to the product of `m` and `n`, then `τ` does
not vanish at a point of `U` if and only if neither `m` nor `n` does. -/
theorem mem_nonvanishingLocus_iff_of_resTop_eq [IsInvertibleModule X F]
    [IsInvertibleModule X G] {U : X.Opens} (τ : Γ((F ⊗ G : X.Modules), ⊤))
    (m : Γ(F, U)) (n : Γ(G, U))
    (h : (F ⊗ G : X.Modules).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op τ =
      DCAG.SectionTensorFormula.tensorSection F G m n)
    {x : X} (hx : x ∈ U) :
    x ∈ nonvanishingLocus (F ⊗ G : X.Modules) τ ↔
      ((F.presheaf.germ U x hx).hom m ∉ maximalSmul F x ∧
        (G.presheaf.germ U x hx).hom n ∉ maximalSmul G x) := by
  rw [mem_nonvanishingLocus_iff,
    ← TopCat.Presheaf.Γgerm_res_apply (C := Ab.{u}) (i := homOfLE (le_top : U ≤ ⊤))
      (F ⊗ G : X.Modules).presheaf x hx τ, h]
  exact germ_tensorSection_notMem_maximalSmul_iff m n hx

end Product

end DCAG.TensorSectionProduct
