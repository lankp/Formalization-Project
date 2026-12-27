/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Basic
public import FourierMukai.DirectImageLocalization.Lift

/-!
# Direct images with fibres of dimension at most two are localizations

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y`, all of
whose fibres have dimension at most two.  For a closed subset `Z ⊆ |X|`, the direct image identifies
`D^b_{coh,Z}(X)` with the Verdier quotient of `D^b_{coh,|f|⁻¹(Z)}(Y)` by the kernel of `Rf_*`.

## Main results

* `FourierMukai.DirectImageLocalization.isEquivalence_quotientPush`: the functor `Φ^Z_f` is an
  equivalence.

## References

* [Lan26m] P. Lank, Theorem A.5 (= Theorem 1.4).

## Tags

derived direct image, Verdier quotient, localization, proper morphism
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- Let `P ⟶ Q ⟶ C ⟶ P⟦1⟧` be a distinguished triangle whose third object lies in `D^{≤ a - 2}`.
Then every morphism from `P` to an object of `D^{≥ a}` factors through `P ⟶ Q`. -/
private theorem exists_fac_of_isLE_of_isGE {P Q C A : D B S hS Y} {q : P ⟶ Q} {p : Q ⟶ C}
    {d : C ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk q p d ∈ distTriang _) {a : ℤ} (hC : C.IsLE (a - 2))
    (hA : A.IsGE a) (g : P ⟶ A) : ∃ σ : Q ⟶ A, q ≫ σ = g := by
  have hC' : (C⟦(-1 : ℤ)⟧).IsLE (a - 1) :=
    DerivedCategory.TStructure.t.isLE_shift C (a - 2) (-1) (a - 1) (by lia)
  obtain ⟨σ, hσ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) g
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ (a - 1) a (by lia) hC' hA)
  exact ⟨σ, hσ.symm⟩

/-- Let `F ⊣ G` be an adjunction whose unit at `G(A)` is an isomorphism, `φ : G(A) ⟶ G(A')` a
morphism, and `q : F(G(A)) ⟶ Q` a morphism such that `G(q)` is an isomorphism.  If the counit at `A`
is `q` followed by `σ`, and `F(φ)` followed by the counit at `A'` is `q` followed by `ρ`, then
`G(σ)` is an isomorphism and `φ` is `G(ρ) ∘ G(σ)⁻¹`. -/
private theorem isIso_map_and_map_eq_of_fac {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {A A' Q : D} [IsIso (adj.unit.app (G.obj A))]
    (φ : G.obj A ⟶ G.obj A') (q : F.obj (G.obj A) ⟶ Q) [IsIso (G.map q)] {σ : Q ⟶ A} {ρ : Q ⟶ A'}
    (hσ : q ≫ σ = adj.counit.app A) (hρ : q ≫ ρ = F.map φ ≫ adj.counit.app A') :
    IsIso (G.map σ) ∧ G.map ρ = G.map σ ≫ φ := by
  let w : G.obj A ⟶ G.obj Q := adj.unit.app (G.obj A) ≫ G.map q
  have : IsIso w := IsIso.comp_isIso
  -- `G(ε_A)` is inverse to the unit
  have hwσ : w ≫ G.map σ = 𝟙 (G.obj A) := by
    rw [Category.assoc, ← G.map_comp, hσ, adj.right_triangle_components]
  -- naturality of the unit, and the triangle identity at `A'`
  have hwρ : w ≫ G.map ρ = φ := by
    rw [Category.assoc, ← G.map_comp, hρ, G.map_comp, ← reassoc_of% (adj.unit.naturality φ),
      adj.right_triangle_components, Category.comp_id]
  have : IsIso (w ≫ G.map σ) := hwσ ▸ IsIso.id _
  exact ⟨IsIso.of_isIso_comp_left w _, (cancel_epi w).1 (by rw [hwρ, reassoc_of% hwσ])⟩

variable {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) (h : IsStructureUnitIso f)
  (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)} (hZ : IsClosed Z)

include hf h h2 hZ in
/-- For `A` and `A'` in `D^b_{coh,|f|⁻¹(Z)}(Y)` and `φ : Rf_* A ⟶ Rf_* A'` there are an object `Q`
of `D^b_{coh,|f|⁻¹(Z)}(Y)` and morphisms `σ : Q ⟶ A` and `ρ : Q ⟶ A'` such that `Rf_*(σ)` is an
isomorphism and `Rf_*(ρ) = φ ∘ Rf_*(σ)`. -/
private theorem exists_roof {A A' : D B S hS Y} (hA : DbCohSupported Y (ptsMap f ⁻¹' Z) A)
    (hA' : DbCohSupported Y (ptsMap f ⁻¹' Z) A') (φ : (push f).obj A ⟶ (push f).obj A') :
    ∃ (Q : D B S hS Y) (_ : DbCohSupported Y (ptsMap f ⁻¹' Z) Q) (σ : Q ⟶ A) (ρ : Q ⟶ A'),
      IsIso ((push f).map σ) ∧ (push f).map ρ = (push f).map σ ≫ φ := by
  -- the object `M = Rf_* A` and an integer `min a a'` with `A` and `A'` in `D^{≥ min a a'}`
  have hM := dbCohSupported_push f hX hf hZ _ hA
  obtain ⟨⟨a, -, ha, -⟩, -⟩ := (Perfectness.dbqc_iff _).1 hA.1.1
  obtain ⟨⟨a', -, ha', -⟩, -⟩ := (Perfectness.dbqc_iff _).1 hA'.1.1
  have hAa : A.IsGE (min a a') := DerivedCategory.TStructure.t.isGE_of_ge _ _ a (min_le_left _ _)
  have hAa' : A'.IsGE (min a a') :=
    DerivedCategory.TStructure.t.isGE_of_ge _ _ a' (min_le_right _ _)
  obtain ⟨Q, C, q, p, d, hQ, hq, hT, hC⟩ :=
    exists_hom_isIso_push_map hX hf h h2 hZ hM (min a a' - 2)
  have hη := h.isIso_unit_app hf ((Perfectness.dbqc_iff _).1 hM.1.1).2
  -- the counit at `A`, and `φ` followed by the counit at `A'`, factor through `q`
  obtain ⟨σ, hσ⟩ := exists_fac_of_isLE_of_isGE hT hC hAa ((pullPushAdj f).counit.app A)
  obtain ⟨ρ, hρ⟩ := exists_fac_of_isLE_of_isGE hT hC hAa'
    ((pull f).map φ ≫ (pullPushAdj f).counit.app A')
  exact ⟨Q, hQ, σ, ρ, isIso_map_and_map_eq_of_fac (pullPushAdj f) φ q hσ hρ⟩

include h h2 in
/-- The functor `Φ^Z_f` is essentially surjective. -/
private theorem essSurj_quotientPush : (quotientPush f hX hf hZ).EssSurj where
  mem_essImage M := by
    obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_nonempty_iso_push hX hf h h2 hZ M.property
    exact ⟨(toSupportedQuotient f Z).obj ⟨Q, hQ⟩, ⟨(quotientPushIso f hX hf hZ).app ⟨Q, hQ⟩ ≪≫
      (DbCohSupported X Z).isoMk e.symm⟩⟩

include h h2 in
/-- For `A` and `A'` in `D^b_{coh,|f|⁻¹(Z)}(Y)`, every morphism `Rf_* A ⟶ Rf_* A'` is the image
under `Φ^Z_f` of a morphism of the quotient. -/
private theorem exists_quotientPush_map_eq
    (A A' : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (φ : (supportedPush f hX hf hZ).obj A ⟶ (supportedPush f hX hf hZ).obj A') :
    ∃ g : (toSupportedQuotient f Z).obj A ⟶ (toSupportedQuotient f Z).obj A',
      (quotientPush f hX hf hZ).map g = (quotientPushIso f hX hf hZ).hom.app A ≫ φ ≫
        (quotientPushIso f hX hf hZ).inv.app A' := by
  let q := toSupportedQuotient f Z
  let Φ := quotientPush f hX hf hZ
  let R := supportedPush f hX hf hZ
  let e : q ⋙ Φ ≅ R := quotientPushIso f hX hf hZ
  obtain ⟨Q₀, hQ₀, σ₀, ρ₀, hσ₀, hρ₀⟩ := exists_roof hX hf h h2 hZ A.property A'.property φ.hom
  let Q : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory := ⟨Q₀, hQ₀⟩
  let σ : Q ⟶ A := ObjectProperty.homMk σ₀
  let ρ : Q ⟶ A' := ObjectProperty.homMk ρ₀
  have hσ : IsIso (R.map σ) :=
    have : IsIso ((DbCohSupported X Z).ι.map (R.map σ)) := hσ₀
    isIso_of_reflects_iso _ (DbCohSupported X Z).ι
  have hρ : R.map ρ = R.map σ ≫ φ := (DbCohSupported X Z).ι.map_injective hρ₀
  -- the cone of `σ` lies in the kernel, so `σ` is invertible in the quotient
  have hσ' : (supportedKernel f Z).trW σ := by
    obtain ⟨C, p, d, hT⟩ := distinguished_cocone_triangle σ
    refine ⟨C, p, d, hT, ?_⟩
    rw [← kernel_supportedPush f hX hf hZ]
    exact (Triangle.isZero₃_iff_isIso₁ _ (R.map_distinguished _ hT)).2 hσ
  have : IsIso (q.map σ) := Localization.inverts q _ σ hσ'
  refine ⟨inv (q.map σ) ≫ q.map ρ, ?_⟩
  change Φ.map _ = e.hom.app A ≫ φ ≫ e.inv.app A'
  rw [Φ.map_comp, Φ.map_inv, IsIso.inv_comp_eq, ← cancel_mono (e.hom.app A')]
  calc Φ.map (q.map ρ) ≫ e.hom.app A'
    _ = e.hom.app Q ≫ R.map σ ≫ φ := hρ ▸ e.hom.naturality ρ
    _ = Φ.map (q.map σ) ≫ e.hom.app A ≫ φ := (e.hom.naturality_assoc σ φ).symm
    _ = _ := by
      rw [Category.assoc, Category.assoc, Category.assoc, e.inv_hom_id_app]
      exact congrArg (fun a ↦ Φ.map (q.map σ) ≫ e.hom.app A ≫ a) (Category.comp_id φ).symm

include h h2 in
/-- The functor `Φ^Z_f` is full. -/
private theorem full_quotientPush : (quotientPush f hX hf hZ).Full where
  map_surjective {K L} ψ := by
    let q := toSupportedQuotient f Z
    let Φ := quotientPush f hX hf hZ
    let e := quotientPushIso f hX hf hZ
    have := Localization.essSurj q (supportedKernel f Z).trW
    let eK := q.objObjPreimageIso K
    let eL := q.objObjPreimageIso L
    obtain ⟨g, hg⟩ := exists_quotientPush_map_eq hX hf h h2 hZ _ _
      (e.inv.app (q.objPreimage K) ≫ (Φ.map eK.hom ≫ ψ ≫ Φ.map eL.inv) ≫
        e.hom.app (q.objPreimage L))
    have hg' : Φ.map g = Φ.map eK.hom ≫ ψ ≫ Φ.map eL.inv := by
      refine hg.trans ?_
      rw [Category.assoc, Category.assoc, e.hom_inv_id_app, e.hom_inv_id_app_assoc]
      exact Category.comp_id _
    refine ⟨eK.inv ≫ g ≫ eL.hom, ?_⟩
    change Φ.map _ = ψ
    rw [Φ.map_comp, Φ.map_comp, hg', Category.assoc, Category.assoc, ← Φ.map_comp, eL.inv_hom_id,
      Φ.map_id, Category.comp_id, ← Φ.map_comp_assoc, eK.inv_hom_id, Φ.map_id, Category.id_comp]

/-- **Theorem A.5** (`thm:cd2-localization`), which is **Theorem 1.4** (`thm:intro-cd2`): let
`f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y`, all of whose
fibres over the points of `X` have dimension at most two.  Then the functor
`Φ^Z_f : D^b_{coh,|f|⁻¹(Z)}(Y)/ker(Rf_*) ⥤ D^b_{coh,Z}(X)` is an equivalence for every closed subset
`Z` of `|X|`.

Source statement: "Assume [Setup A.1].  Suppose that
$\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$.  Then $\Phi^Z_f$ is
an equivalence for every closed subset $Z \subseteq |X|$."

Setup A.1 reads "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces such that
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$."  That `Y` is Noetherian follows from the
other hypotheses and is not assumed. -/
@[paper Lan26m "thm:cd2-localization", paper Lan26m "thm:intro-cd2"]
theorem isEquivalence_quotientPush (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)}
    (hZ : IsClosed Z) : (quotientPush f hX hf hZ).IsEquivalence :=
  have := full_quotientPush hX hf h h2 hZ
  { faithful := faithful_quotientPush_of_full f hX hf hZ
    full := this
    essSurj := essSurj_quotientPush hX hf h h2 hZ }

end FourierMukai.DirectImageLocalization
