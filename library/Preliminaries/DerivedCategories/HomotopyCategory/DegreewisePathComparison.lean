/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/DegreewisePathComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Preliminaries.DerivedCategories.BaseChangePathComparison

/-!
# Two paths of isomorphisms on homotopy categories

Isomorphisms `F₀ ⋙ q₁ ≅ y₁ ⋙ F₁` and `F₁ ⋙ q₂ ≅ y₂ ⋙ F₂` of additive functors form a path from
`F₀ ⋙ q₁ ⋙ q₂` to `y₁ ⋙ y₂ ⋙ F₂`. If two such paths agree up to an endomorphism, so do the paths
that they induce on homotopy categories and between derived functors.

## Main definitions

* `DCAG.Homology.homotopyEdgeIso`: the isomorphism on homotopy categories that an isomorphism
  `F₀ ⋙ q₁ ≅ y₁ ⋙ F₁` induces.
* `DCAG.Homology.pathNatTrans`: the transformation given by a path.

## Main results

* `DCAG.Homology.paths_comp_eq_quotient`: the statement on derived functors.
* `DCAG.Homology.exists_app_eq_comp_map`: two paths differ by an endomorphism if `F₂` is fully
  faithful.
-/

@[expose] public section

open CategoryTheory

namespace DCAG.Homology

variable {MR MR' MA MA' V₀ V₁ V₁' V₂ T : Type*} [Category MR] [Category MR'] [Category MA]
  [Category MA'] [Category V₀] [Category V₁] [Category V₁'] [Category V₂] [Preadditive MR]
  [Preadditive MR'] [Preadditive MA] [Preadditive MA'] [Preadditive V₀] [Preadditive V₁]
  [Preadditive V₁'] [Preadditive V₂]
  {F₀ : MR ⥤ V₀} {F₁ : MR' ⥤ V₁} {F₁' : MA ⥤ V₁'} {F₂ : MA' ⥤ V₂}
  [F₀.Additive] [F₁.Additive] [F₁'.Additive] [F₂.Additive]
  {q₁ : V₀ ⥤ V₁} {q₂ : V₁ ⥤ V₂} {q₁' : V₀ ⥤ V₁'} {q₂' : V₁' ⥤ V₂}
  [q₁.Additive] [q₂.Additive] [q₁'.Additive] [q₂'.Additive]
  {y₁ : MR ⥤ MR'} {y₂ : MR' ⥤ MA'} {y₁' : MR ⥤ MA} {y₂' : MA ⥤ MA'} {yc : MR ⥤ MA'}
  [y₁.Additive] [y₂.Additive] [y₁'.Additive] [y₂'.Additive] [yc.Additive]
  {Ψ : T → (V₀ ⥤ V₂)} [∀ t, (Ψ t).Additive]

/-- The isomorphism `q₁ (F₀ (K)) ≅ F₁ (y₁ (K))` in the homotopy category, for complexes `K`, that an
isomorphism `r : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁` of additive functors induces. -/
noncomputable def homotopyEdgeIso (r : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁) :
    (F₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _) ⋙
        q₁.mapHomotopyCategory (ComplexShape.up ℤ) ≅
      y₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _ :=
  NatIso.ofComponents (fun K ↦ (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).mapIso
      ((Functor.mapHomologicalComplexCompIso r (ComplexShape.up ℤ) ≪≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (y₁ ⋙ F₁))
          (ComplexShape.up ℤ)).symm).app K))
    (fun φ ↦ ((HomotopyCategory.quotient _ _).map_comp _ _).symm.trans
      ((congrArg (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
        ((Functor.mapHomologicalComplexCompIso r (ComplexShape.up ℤ) ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (y₁ ⋙ F₁))
            (ComplexShape.up ℤ)).symm).hom.naturality φ)).trans
        ((HomotopyCategory.quotient _ _).map_comp _ _)))

/-- The isomorphism `homotopyEdgeIso r` is, at a complex, given by `r` in each degree. -/
theorem homotopyEdgeIso_hom_app (r : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁) (K : CochainComplex MR ℤ) :
    (homotopyEdgeIso r).hom.app K = (HomotopyCategory.quotient _ _).map
      ((Functor.mapHomologicalComplexCompIso r (ComplexShape.up ℤ) ≪≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (y₁ ⋙ F₁))
          (ComplexShape.up ℤ)).symm).hom.app K) :=
  rfl

/-- If two paths agree up to `τm` on objects, they agree up to `τm` on complexes. -/
private theorem chain_paths_eq {H : V₀ ⥤ V₂} [H.Additive] (e : q₁ ⋙ q₂ ≅ H) (e' : q₁' ⋙ q₂' ≅ H)
    (r₁ : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁) (r₂ : F₁ ⋙ q₂ ≅ y₂ ⋙ F₂) (r₁' : F₀ ⋙ q₁' ≅ y₁' ⋙ F₁')
    (r₂' : F₁' ⋙ q₂' ≅ y₂' ⋙ F₂) (s : y₁ ⋙ y₂ ⟶ yc) (s' : y₁' ⋙ y₂' ⟶ yc) (τm : yc ⟶ yc)
    (hmod : ∀ M, e.inv.app (F₀.obj M) ≫ q₂.map (r₁.hom.app M) ≫ r₂.hom.app (y₁.obj M) ≫
        F₂.map (s.app M) =
      e'.inv.app (F₀.obj M) ≫ q₂'.map (r₁'.hom.app M) ≫ r₂'.hom.app (y₁'.obj M) ≫
        F₂.map (s'.app M) ≫ F₂.map (τm.app M))
    (K : CochainComplex MR ℤ) :
    (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).inv.app
          ((F₀.mapHomologicalComplex _).obj K) ≫
        (q₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso r₁ (ComplexShape.up ℤ) ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (y₁ ⋙ F₁))
              (ComplexShape.up ℤ)).symm).hom.app K) ≫
        (Functor.mapHomologicalComplexCompIso r₂ (ComplexShape.up ℤ) ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (y₂ ⋙ F₂))
              (ComplexShape.up ℤ)).symm).hom.app ((y₁.mapHomologicalComplex _).obj K) ≫
        (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex s (ComplexShape.up ℤ)).app K) =
      ((Functor.mapHomologicalComplexCompIso e' (ComplexShape.up ℤ)).inv.app
          ((F₀.mapHomologicalComplex _).obj K) ≫
        (q₂'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso r₁' (ComplexShape.up ℤ) ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (y₁' ⋙ F₁'))
              (ComplexShape.up ℤ)).symm).hom.app K) ≫
        (Functor.mapHomologicalComplexCompIso r₂' (ComplexShape.up ℤ) ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (y₂' ⋙ F₂))
              (ComplexShape.up ℤ)).symm).hom.app ((y₁'.mapHomologicalComplex _).obj K) ≫
        (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex s' (ComplexShape.up ℤ)).app K)) ≫
        (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex τm (ComplexShape.up ℤ)).app K) := by
  ext n
  simpa [Functor.mapHomologicalComplexCompIso] using hmod (K.X n)

/-- If two paths agree up to `τm` on objects, they agree up to `τ` on homotopy categories, where `τ`
is `τm` on the complexes `yc (K)`. -/
private theorem quotient_paths_eq {h h' : T} (w : h = h') (e : q₁ ⋙ q₂ ≅ Ψ h')
    (e' : q₁' ⋙ q₂' ≅ Ψ h) (r₁ : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁) (r₂ : F₁ ⋙ q₂ ≅ y₂ ⋙ F₂)
    (r₁' : F₀ ⋙ q₁' ≅ y₁' ⋙ F₁') (r₂' : F₁' ⋙ q₂' ≅ y₂' ⋙ F₂) (s : y₁ ⋙ y₂ ⟶ yc)
    (s' : y₁' ⋙ y₂' ⟶ yc) (τm : yc ⟶ yc)
    (τ : 𝟭 (CochainComplex MA' ℤ) ⟶ 𝟭 (CochainComplex MA' ℤ))
    (hτ : ∀ K, τ.app ((yc.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      (NatTrans.mapHomologicalComplex τm (ComplexShape.up ℤ)).app K)
    (hmod : ∀ M, e.inv.app (F₀.obj M) ≫ q₂.map (r₁.hom.app M) ≫ r₂.hom.app (y₁.obj M) ≫
        F₂.map (s.app M) =
      (eqToHom (congrArg Ψ w.symm) : Ψ h' ⟶ Ψ h).app (F₀.obj M) ≫ e'.inv.app (F₀.obj M) ≫
        q₂'.map (r₁'.hom.app M) ≫ r₂'.hom.app (y₁'.obj M) ≫ F₂.map (s'.app M) ≫
        F₂.map (τm.app M))
    (K : CochainComplex MR ℤ) :
    (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).inv.app
          ((HomotopyCategory.quotient _ _).obj ((F₀.mapHomologicalComplex _).obj K)) ≫
        (q₂.mapHomotopyCategory (ComplexShape.up ℤ)).map ((homotopyEdgeIso r₁).hom.app K) ≫
        (homotopyEdgeIso r₂).hom.app ((y₁.mapHomologicalComplex _).obj K) ≫
        (F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex s (ComplexShape.up ℤ)).app K) =
      (Functor.mapHomotopyCategoryCompIso e' (ComplexShape.up ℤ) ≪≫
          eqToIso (congrArg (fun t ↦ (Ψ t).mapHomotopyCategory (ComplexShape.up ℤ)) w)).inv.app
          ((HomotopyCategory.quotient _ _).obj ((F₀.mapHomologicalComplex _).obj K)) ≫
        (q₂'.mapHomotopyCategory (ComplexShape.up ℤ)).map ((homotopyEdgeIso r₁').hom.app K) ≫
        (homotopyEdgeIso r₂').hom.app ((y₁'.mapHomologicalComplex _).obj K) ≫
        (F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex s' (ComplexShape.up ℤ)).app K) ≫
        (F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _).map
          (τ.app ((yc.mapHomologicalComplex _).obj K)) := by
  subst w
  simp only [eqToHom_refl, NatTrans.id_app, Category.id_comp] at hmod
  have hc := congrArg (HomotopyCategory.quotient V₂ (ComplexShape.up ℤ)).map
    (chain_paths_eq e e' r₁ r₂ r₁' r₂' s s' τm hmod K)
  simp only [Category.assoc, Functor.map_comp] at hc
  rw [hτ, eqToIso_refl, Iso.trans_refl]
  exact hc

/-- Consider derived base change isomorphisms `β₁, β₂` and `β₁', β₂'` along two paths, given on
complexes by the isomorphisms `r₁, r₂` and `r₁', r₂'` of additive functors. If the two paths agree
up to `τm` on objects (`hmod`), the composites of the derived isomorphisms agree up to `Φ₂ (t)`. -/
theorem paths_comp_eq_quotient {D₀ D₁ D₁' D₂ E₀ E₁ E₁' E₂ : Type*} [Category D₀] [Category D₁]
    [Category D₁'] [Category D₂] [Category E₀] [Category E₁] [Category E₁'] [Category E₂]
    {Q₀ : CochainComplex MR ℤ ⥤ D₀} {Q₁ : CochainComplex MR' ℤ ⥤ D₁}
    {Q₁' : CochainComplex MA ℤ ⥤ D₁'} {Q₂ : CochainComplex MA' ℤ ⥤ D₂}
    {P₀ : HomotopyCategory V₀ (ComplexShape.up ℤ) ⥤ E₀}
    {P₁ : HomotopyCategory V₁ (ComplexShape.up ℤ) ⥤ E₁}
    {P₁' : HomotopyCategory V₁' (ComplexShape.up ℤ) ⥤ E₁'}
    {P₂ : HomotopyCategory V₂ (ComplexShape.up ℤ) ⥤ E₂}
    {Φ₀ : D₀ ⥤ E₀} {Φ₁ : D₁ ⥤ E₁} {Φ₁' : D₁' ⥤ E₁'} {Φ₂ : D₂ ⥤ E₂}
    {e₀ : Q₀ ⋙ Φ₀ ≅
      (F₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _) ⋙ P₀}
    {e₁ : Q₁ ⋙ Φ₁ ≅
      (F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _) ⋙ P₁}
    {e₁' : Q₁' ⋙ Φ₁' ≅
      (F₁'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _) ⋙ P₁'}
    {e₂ : Q₂ ⋙ Φ₂ ≅
      (F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _) ⋙ P₂}
    {X₁ : D₀ ⥤ D₁} {X₂ : D₁ ⥤ D₂} {X₁' : D₀ ⥤ D₁'} {X₂' : D₁' ⥤ D₂} {X : D₀ ⥤ D₂}
    {κ₁ : Q₀ ⋙ X₁ ⟶ y₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q₁}
    {κ₂ : Q₁ ⋙ X₂ ⟶ y₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q₂}
    {κ₁' : Q₀ ⋙ X₁' ⟶ y₁'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q₁'}
    {κ₂' : Q₁' ⋙ X₂' ⟶ y₂'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q₂}
    {κ : Q₀ ⋙ X ⟶ yc.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q₂}
    {ε : X₁ ⋙ X₂ ⟶ X} {ε' : X₁' ⋙ X₂' ⟶ X}
    {L₁ : E₀ ⥤ E₁} {L₂ : E₁ ⥤ E₂} {L₁' : E₀ ⥤ E₁'} {L₂' : E₁' ⥤ E₂}
    {ℓ₁ : P₀ ⋙ L₁ ⟶ q₁.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ P₁}
    {ℓ₂ : P₁ ⋙ L₂ ⟶ q₂.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ P₂}
    {ℓ₁' : P₀ ⋙ L₁' ⟶ q₁'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ P₁'}
    {ℓ₂' : P₁' ⋙ L₂' ⟶ q₂'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ P₂}
    {β₁ : Φ₀ ⋙ L₁ ≅ X₁ ⋙ Φ₁} {β₂ : Φ₁ ⋙ L₂ ≅ X₂ ⋙ Φ₂} {β₁' : Φ₀ ⋙ L₁' ≅ X₁' ⋙ Φ₁'}
    {β₂' : Φ₁' ⋙ L₂' ≅ X₂' ⋙ Φ₂}
    (Lf : T → (E₀ ⥤ E₂))
    (ℓf : ∀ t, P₀ ⋙ Lf t ⟶ (Ψ t).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ P₂)
    {h h' : T} (w : h = h') {g : L₁ ⋙ L₂ ≅ Lf h'} {g₁ : L₁' ⋙ L₂' ≅ Lf h}
    {g' : L₁' ⋙ L₂' ≅ Lf h'}
    {γ : q₁.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ q₂.mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (Ψ h').mapHomotopyCategory (ComplexShape.up ℤ)}
    {γ₁ : q₁'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        q₂'.mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (Ψ h).mapHomotopyCategory (ComplexShape.up ℤ)}
    {γ' : q₁'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        q₂'.mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (Ψ h').mapHomotopyCategory (ComplexShape.up ℤ)}
    (e : q₁ ⋙ q₂ ≅ Ψ h') (e' : q₁' ⋙ q₂' ≅ Ψ h)
    (r₁ : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁) (r₂ : F₁ ⋙ q₂ ≅ y₂ ⋙ F₂) (r₁' : F₀ ⋙ q₁' ≅ y₁' ⋙ F₁')
    (r₂' : F₁' ⋙ q₂' ≅ y₂' ⋙ F₂) (s : y₁ ⋙ y₂ ⟶ yc) (s' : y₁' ⋙ y₂' ⟶ yc) (τm : yc ⟶ yc)
    {t : 𝟭 D₂ ⟶ 𝟭 D₂} {τ : 𝟭 (CochainComplex MA' ℤ) ⟶ 𝟭 (CochainComplex MA' ℤ)}
    (hg' : g' = g₁ ≪≫ eqToIso (congrArg Lf w))
    (hγ' : γ' = γ₁ ≪≫
      eqToIso (congrArg (fun t ↦ (Ψ t).mapHomotopyCategory (ComplexShape.up ℤ)) w))
    (hγ : γ = Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))
    (hγ₁ : γ₁ = Functor.mapHomotopyCategoryCompIso e' (ComplexShape.up ℤ))
    (W : MorphismProperty (CochainComplex MR ℤ)) [Q₀.IsLocalization W]
    (hX : (X ⋙ Φ₂).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight κ Φ₂) W)
    (ht : ∀ K, e₂.inv.app K ≫ Φ₂.map (t.app (Q₂.obj K)) =
      P₂.map ((F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _).map
        (τ.app K)) ≫ e₂.inv.app K)
    (hg : ∀ M, g.hom.app (P₀.obj M) ≫ (ℓf h').app M =
      L₂.map (ℓ₁.app M) ≫ ℓ₂.app ((q₁.mapHomotopyCategory (ComplexShape.up ℤ)).obj M) ≫
        P₂.map (γ.hom.app M))
    (h₁ : ∀ M, g₁.hom.app (P₀.obj M) ≫ (ℓf h).app M =
      L₂'.map (ℓ₁'.app M) ≫ ℓ₂'.app ((q₁'.mapHomotopyCategory (ComplexShape.up ℤ)).obj M) ≫
        P₂.map (γ₁.hom.app M))
    (hτ : ∀ K, τ.app ((yc.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      (NatTrans.mapHomologicalComplex τm (ComplexShape.up ℤ)).app K)
    (hmod : ∀ M, e.inv.app (F₀.obj M) ≫ q₂.map (r₁.hom.app M) ≫ r₂.hom.app (y₁.obj M) ≫
        F₂.map (s.app M) =
      (eqToHom (congrArg Ψ w.symm) : Ψ h' ⟶ Ψ h).app (F₀.obj M) ≫ e'.inv.app (F₀.obj M) ≫
        q₂'.map (r₁'.hom.app M) ≫ r₂'.hom.app (y₁'.obj M) ≫ F₂.map (s'.app M) ≫
        F₂.map (τm.app M))
    (hε : ∀ K, ε.app (Q₀.obj K) ≫ κ.app K =
      X₂.map (κ₁.app K) ≫ κ₂.app ((y₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        Q₂.map ((NatTrans.mapHomologicalComplex s (ComplexShape.up ℤ)).app K))
    (hβ₁ : ∀ K, β₁.hom.app (Q₀.obj K) ≫ Φ₁.map (κ₁.app K) =
      L₁.map (e₀.hom.app K) ≫ ℓ₁.app ((F₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          HomotopyCategory.quotient _ _).obj K) ≫ P₁.map ((homotopyEdgeIso r₁).hom.app K) ≫
        e₁.inv.app ((y₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hβ₂ : ∀ K, β₂.hom.app (Q₁.obj K) ≫ Φ₂.map (κ₂.app K) =
      L₂.map (e₁.hom.app K) ≫ ℓ₂.app ((F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          HomotopyCategory.quotient _ _).obj K) ≫ P₂.map ((homotopyEdgeIso r₂).hom.app K) ≫
        e₂.inv.app ((y₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hε' : ∀ K, ε'.app (Q₀.obj K) ≫ κ.app K =
      X₂'.map (κ₁'.app K) ≫ κ₂'.app ((y₁'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        Q₂.map ((NatTrans.mapHomologicalComplex s' (ComplexShape.up ℤ)).app K))
    (hβ₁' : ∀ K, β₁'.hom.app (Q₀.obj K) ≫ Φ₁'.map (κ₁'.app K) =
      L₁'.map (e₀.hom.app K) ≫ ℓ₁'.app ((F₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          HomotopyCategory.quotient _ _).obj K) ≫ P₁'.map ((homotopyEdgeIso r₁').hom.app K) ≫
        e₁'.inv.app ((y₁'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (hβ₂' : ∀ K, β₂'.hom.app (Q₁'.obj K) ≫ Φ₂.map (κ₂'.app K) =
      L₂'.map (e₁'.hom.app K) ≫ ℓ₂'.app ((F₁'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          HomotopyCategory.quotient _ _).obj K) ≫ P₂.map ((homotopyEdgeIso r₂').hom.app K) ≫
        e₂.inv.app ((y₂'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (N : D₀) :
    L₂.map (β₁.hom.app N) ≫ β₂.hom.app (X₁.obj N) ≫ Φ₂.map (ε.app N) =
      g.hom.app (Φ₀.obj N) ≫ g'.inv.app (Φ₀.obj N) ≫
        L₂'.map (β₁'.hom.app N) ≫ β₂'.hom.app (X₁'.obj N) ≫ Φ₂.map (ε'.app N) ≫
        Φ₂.map (t.app (X.obj N)) := by
  subst hγ hγ₁ hγ'
  exact DCAG.CategoryTheory.BaseChange.paths_comp_eq_congr Lf
    (fun t ↦ (Ψ t).mapHomotopyCategory (ComplexShape.up ℤ)) ℓf w hg' rfl W hX ht hg h₁
    (quotient_paths_eq w e e' r₁ r₂ r₁' r₂' s s' τm τ hτ hmod)
    hε hβ₁ hβ₂ hε' hβ₁' hβ₂' N

section Central

variable {M₀ M₁ M₂ N₀ N₁ N₂ M₁' N₁' : Type*} [Category M₀] [Category M₁] [Category M₂]
  [Category N₀] [Category N₁] [Category N₂] [Category M₁'] [Category N₁']

/-- The transformation `F₀ ⋙ H ⟶ yc ⋙ F₂` along a path: the inverse of `e : q₁ ⋙ q₂ ≅ H`, the
isomorphisms `r₁` and `r₂`, and `F₂` of `s : y₁ ⋙ y₂ ⟶ yc`. -/
def pathNatTrans {F₀ : M₀ ⥤ N₀} {F₁ : M₁ ⥤ N₁} {F₂ : M₂ ⥤ N₂} {q₁ : N₀ ⥤ N₁} {q₂ : N₁ ⥤ N₂}
    {H : N₀ ⥤ N₂} {y₁ : M₀ ⥤ M₁} {y₂ : M₁ ⥤ M₂} {yc : M₀ ⥤ M₂} (e : q₁ ⋙ q₂ ≅ H)
    (r₁ : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁) (r₂ : F₁ ⋙ q₂ ≅ y₂ ⋙ F₂) (s : y₁ ⋙ y₂ ⟶ yc) :
    F₀ ⋙ H ⟶ yc ⋙ F₂ :=
  Functor.whiskerLeft F₀ e.inv ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight r₁.hom q₂ ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft y₁ r₂.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight s F₂

/-- The components of `pathNatTrans e r₁ r₂ s`. -/
theorem pathNatTrans_app {F₀ : M₀ ⥤ N₀} {F₁ : M₁ ⥤ N₁} {F₂ : M₂ ⥤ N₂} {q₁ : N₀ ⥤ N₁}
    {q₂ : N₁ ⥤ N₂} {H : N₀ ⥤ N₂} {y₁ : M₀ ⥤ M₁} {y₂ : M₁ ⥤ M₂} {yc : M₀ ⥤ M₂}
    (e : q₁ ⋙ q₂ ≅ H) (r₁ : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁) (r₂ : F₁ ⋙ q₂ ≅ y₂ ⋙ F₂) (s : y₁ ⋙ y₂ ⟶ yc)
    (M : M₀) :
    (pathNatTrans e r₁ r₂ s).app M =
      e.inv.app (F₀.obj M) ≫ q₂.map (r₁.hom.app M) ≫ r₂.hom.app (y₁.obj M) ≫ F₂.map (s.app M) := by
  simp [pathNatTrans]

/-- An equality of two paths up to `τm`, read at an object. -/
theorem app_eq_of_pathNatTrans_eq {T : Type*} {Ψ : T → (N₀ ⥤ N₂)} {h h' : T} (w : h = h')
    {F₀ : M₀ ⥤ N₀} {F₁ : M₁ ⥤ N₁} {F₁' : M₁' ⥤ N₁'} {F₂ : M₂ ⥤ N₂} {q₁ : N₀ ⥤ N₁}
    {q₂ : N₁ ⥤ N₂} {q₁' : N₀ ⥤ N₁'} {q₂' : N₁' ⥤ N₂} {y₁ : M₀ ⥤ M₁} {y₂ : M₁ ⥤ M₂}
    {y₁' : M₀ ⥤ M₁'} {y₂' : M₁' ⥤ M₂} {yc : M₀ ⥤ M₂}
    (e : q₁ ⋙ q₂ ≅ Ψ h') (e' : q₁' ⋙ q₂' ≅ Ψ h) (r₁ : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁)
    (r₂ : F₁ ⋙ q₂ ≅ y₂ ⋙ F₂) (r₁' : F₀ ⋙ q₁' ≅ y₁' ⋙ F₁') (r₂' : F₁' ⋙ q₂' ≅ y₂' ⋙ F₂)
    (s : y₁ ⋙ y₂ ⟶ yc) (s' : y₁' ⋙ y₂' ⟶ yc) (τm : yc ⟶ yc)
    (hpath : pathNatTrans e r₁ r₂ s =
      (Functor.whiskerLeft F₀ (eqToHom (congrArg Ψ w.symm)) ≫ pathNatTrans e' r₁' r₂' s') ≫
        Functor.whiskerRight τm F₂)
    (M : M₀) :
    e.inv.app (F₀.obj M) ≫ q₂.map (r₁.hom.app M) ≫ r₂.hom.app (y₁.obj M) ≫ F₂.map (s.app M) =
      (eqToHom (congrArg Ψ w.symm) : Ψ h' ⟶ Ψ h).app (F₀.obj M) ≫ e'.inv.app (F₀.obj M) ≫
        q₂'.map (r₁'.hom.app M) ≫ r₂'.hom.app (y₁'.obj M) ≫ F₂.map (s'.app M) ≫
        F₂.map (τm.app M) := by
  have h₀ := congrArg (fun α ↦ NatTrans.app α M) hpath
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    pathNatTrans_app, Category.assoc] at h₀
  exact h₀

/-- The transformation along a path is an isomorphism if `s` is. -/
instance isIso_pathNatTrans {F₀ : M₀ ⥤ N₀} {F₁ : M₁ ⥤ N₁} {F₂ : M₂ ⥤ N₂} {q₁ : N₀ ⥤ N₁}
    {q₂ : N₁ ⥤ N₂} {H : N₀ ⥤ N₂} {y₁ : M₀ ⥤ M₁} {y₂ : M₁ ⥤ M₂} {yc : M₀ ⥤ M₂}
    (e : q₁ ⋙ q₂ ≅ H) (r₁ : F₀ ⋙ q₁ ≅ y₁ ⋙ F₁) (r₂ : F₁ ⋙ q₂ ≅ y₂ ⋙ F₂) (s : y₁ ⋙ y₂ ⟶ yc)
    [IsIso s] : IsIso (pathNatTrans e r₁ r₂ s) :=
  inferInstanceAs (IsIso (Functor.whiskerLeft F₀ e.inv ≫ _))

/-- Two transformations `F₀ ⋙ H ⟶ yc ⋙ F₂`, the second an isomorphism, differ by an endomorphism of
`yc` if `F₂` is fully faithful. -/
theorem exists_app_eq_comp_map {F₀ : M₀ ⥤ N₀} {F₂ : M₂ ⥤ N₂} {H : N₀ ⥤ N₂} {yc : M₀ ⥤ M₂}
    (Ψa Ψb : F₀ ⋙ H ⟶ yc ⋙ F₂) (hb : IsIso Ψb) (hF : F₂.FullyFaithful) :
    ∃ δ : yc ⟶ yc, ∀ M, Ψa.app M = Ψb.app M ≫ F₂.map (δ.app M) := by
  refine ⟨{ app := fun M ↦ hF.preimage (inv (Ψb.app M) ≫ Ψa.app M)
            naturality := fun M M' φ ↦ hF.map_injective ?_ }, fun M ↦ ?_⟩
  · simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
    have ha := Ψa.naturality φ
    have hb := Ψb.naturality φ
    dsimp only [Functor.comp_obj, Functor.comp_map] at ha hb
    rw [← cancel_epi (Ψb.app M), ← reassoc_of% hb, IsIso.hom_inv_id_assoc, ha]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  · simp only [Functor.FullyFaithful.map_preimage, IsIso.hom_inv_id_assoc]

end Central

end DCAG.Homology
