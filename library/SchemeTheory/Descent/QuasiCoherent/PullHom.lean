/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/SigmaSummands.lean
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiAssembly.lean
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiDatumAssembly.lean
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiTransitionExists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataAsCoalgebra
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebraObj
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver

/-!
# Transitions of descent data

For a pseudofunctor `F` to categories, the transitions of a descent datum are morphisms between
pullbacks of objects along two morphisms.  This file has the rules for pulling such morphisms back
further, and expresses in these terms the transitions of a canonical descent datum, those of a
pulled back descent datum, and when a family of morphisms is a morphism of descent data.

## Main definitions

* `CategoryTheory.Pseudofunctor.pullObjComp`: the comparison of the pullback along a composition
  with the composition of the pullbacks.

## Main results

* `CategoryTheory.Pseudofunctor.pullHom_pullObjComp_conj`: the pullback of a morphism between
  twofold pullbacks.
* `CategoryTheory.Pseudofunctor.pullHom_hom_comp_eq` and
  `CategoryTheory.Pseudofunctor.hom_comm_of_pullHom_comm`: morphisms of descent data in terms of
  the pullbacks of their components.
-/

@[expose] public section

open CategoryTheory Opposite Pseudofunctor.LocallyDiscreteOpToCat

universe w₃ w₂ w₁

namespace CategoryTheory.Pseudofunctor

variable {C : Type*} [Category C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

/-- The pullback of an identity is an identity. -/
theorem pullHom_one {X₁ : C} {M₁ : F.obj (.mk (op X₁))} {Y : C} {f₁ : Y ⟶ X₁}
    {Y' : C} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (h : g ≫ f₁ = gf₁) :
    pullHom (𝟙 ((F.map f₁.op.toLoc).toFunctor.obj M₁)) g gf₁ gf₁ h h = 𝟙 _ := by
  simp [pullHom]

/-- The pullback of an object along a morphism.  It is an abbreviation, so that the lemmas on
pseudofunctors apply. -/
abbrev pullObj {Y Z : C} (g : Y ⟶ Z) (M : F.obj (.mk (op Z))) : F.obj (.mk (op Y)) :=
  (F.map g.op.toLoc).toFunctor.obj M

/-- The comparison of the pullback along `gp = g ≫ p` with the pullback along `p` and then along
`g`. -/
def pullObjComp {Y' Y Z : C} (g : Y' ⟶ Y) (p : Y ⟶ Z) (gp : Y' ⟶ Z) (h : g ≫ p = gp)
    (M : F.obj (.mk (op Z))) : pullObj gp M ≅ pullObj g (pullObj p M) :=
  (Cat.Hom.toNatIso (F.mapComp' p.op.toLoc g.op.toLoc gp.op.toLoc
    (by rw [← h]; cat_disch))).app M

/-- The comparison `pullObjComp` is a component of the composition isomorphism of `F`. -/
theorem pullObjComp_hom {Y' Y Z : C} (g : Y' ⟶ Y) (p : Y ⟶ Z) (gp : Y' ⟶ Z) (h : g ≫ p = gp)
    (M : F.obj (.mk (op Z))) : (pullObjComp g p gp h M).hom =
      (F.mapComp' p.op.toLoc g.op.toLoc gp.op.toLoc
        (by rw [← h]; cat_disch)).hom.toNatTrans.app M := rfl

variable {Z₁ Z₂ : C} {M₁ : F.obj (.mk (op Z₁))}
  {M₂ : F.obj (.mk (op Z₂))}

/-- The pullbacks of a morphism along equal morphisms agree. -/
theorem pullHom_congr_mor {V Y : C} {f₁ : V ⟶ Z₁} {f₂ : V ⟶ Z₂}
    (φ : pullObj f₁ M₁ ⟶ pullObj f₂ M₂) {g g' : Y ⟶ V} (hg : g = g') (gf₁ : Y ⟶ Z₁)
    (gf₂ : Y ⟶ Z₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (h₁' : g' ≫ f₁ = gf₁)
    (h₂' : g' ≫ f₂ = gf₂) :
    pullHom φ g gf₁ gf₂ h₁ h₂ = pullHom φ g' gf₁ gf₂ h₁' h₂' := by
  subst hg; rfl

/-- The pullback of a morphism as a functor and as a transition agree up to the comparisons
`pullObjComp`. -/
theorem map_eq_pullHom' {Y Y' : C} {f₁ : Y ⟶ Z₁} {f₂ : Y ⟶ Z₂}
    (φ : pullObj f₁ M₁ ⟶ pullObj f₂ M₂) (g : Y' ⟶ Y) (gf₁ : Y' ⟶ Z₁) (gf₂ : Y' ⟶ Z₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    (F.map g.op.toLoc).toFunctor.map φ =
      (pullObjComp g f₁ gf₁ h₁ M₁).inv ≫ pullHom φ g gf₁ gf₂ h₁ h₂ ≫
        (pullObjComp g f₂ gf₂ h₂ M₂).hom :=
  map_eq_pullHom φ g gf₁ gf₂ h₁ h₂

section Coherence

variable {Z Y Y' Y'' : C}

/-- The pullback of the comparison for `g ≫ p` along `d` is the comparison for `(d ≫ g) ≫ p`. -/
theorem pullHom_pullObjComp_hom (p : Y ⟶ Z) (g : Y' ⟶ Y) (gp : Y' ⟶ Z) (h : g ≫ p = gp)
    (M : F.obj (.mk (op Z))) (d : Y'' ⟶ Y') (dg : Y'' ⟶ Y)
    (dgp : Y'' ⟶ Z) (h₁ : d ≫ g = dg) (h₂ : d ≫ gp = dgp) (h₃ : dg ≫ p = dgp) :
    pullHom (pullObjComp g p gp h M).hom d dgp dg h₂ h₁ = (pullObjComp dg p dgp h₃ M).hom := by
  simp only [pullObjComp_hom]
  dsimp only [pullHom]
  rw [F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc
    (f₀₁ := p.op.toLoc) (f₁₂ := g.op.toLoc) (f₂₃ := d.op.toLoc) (f₀₂ := gp.op.toLoc)
    (f₁₃ := dg.op.toLoc) (f := dgp.op.toLoc) (h₀₂ := by rw [← h]; cat_disch)
    (h₁₃ := by rw [← h₁]; cat_disch) (hf := by rw [← h₂]; cat_disch)]
  simp

/-- The pullback of the inverse of the comparison for `g ≫ p` along `d` is the inverse of the
comparison for `(d ≫ g) ≫ p`. -/
theorem pullHom_pullObjComp_inv (p : Y ⟶ Z) (g : Y' ⟶ Y) (gp : Y' ⟶ Z) (h : g ≫ p = gp)
    (M : F.obj (.mk (op Z))) (d : Y'' ⟶ Y') (dg : Y'' ⟶ Y)
    (dgp : Y'' ⟶ Z) (h₁ : d ≫ g = dg) (h₂ : d ≫ gp = dgp) (h₃ : dg ≫ p = dgp) :
    pullHom (pullObjComp g p gp h M).inv d dg dgp h₁ h₂ = (pullObjComp dg p dgp h₃ M).inv := by
  have key : pullHom (pullObjComp g p gp h M).inv d dg dgp h₁ h₂ ≫
      (pullObjComp dg p dgp h₃ M).hom = 𝟙 _ := by
    rw [← pullHom_pullObjComp_hom p g gp h M d dg dgp h₁ h₂ h₃,
      ← pullHom_comp (pullObjComp g p gp h M).inv (pullObjComp g p gp h M).hom d dg dgp dg
        h₁ h₂ h₁, Iso.inv_hom_id]
    exact pullHom_one d dg h₁
  calc pullHom (pullObjComp g p gp h M).inv d dg dgp h₁ h₂
      = (pullHom (pullObjComp g p gp h M).inv d dg dgp h₁ h₂ ≫
          (pullObjComp dg p dgp h₃ M).hom) ≫ (pullObjComp dg p dgp h₃ M).inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (pullObjComp dg p dgp h₃ M).inv := by rw [key, Category.id_comp]

/-- The pullback of a morphism between twofold pullbacks, given by a morphism between the
pullbacks along the compositions, is given by the pullback of that morphism. -/
theorem pullHom_pullObjComp_conj (p₁ : Y ⟶ Z₁) (p₂ : Y ⟶ Z₂)
    (g : Y' ⟶ Y) (gp₁ : Y' ⟶ Z₁) (gp₂ : Y' ⟶ Z₂) (e₁ : g ≫ p₁ = gp₁) (e₂ : g ≫ p₂ = gp₂)
    (φ : pullObj gp₁ M₁ ⟶ pullObj gp₂ M₂) (d : Y'' ⟶ Y') (y : Y'' ⟶ Y) (yp₁ : Y'' ⟶ Z₁)
    (yp₂ : Y'' ⟶ Z₂) (hd : d ≫ g = y) (k₁ : d ≫ gp₁ = yp₁) (k₂ : d ≫ gp₂ = yp₂)
    (f₁ : y ≫ p₁ = yp₁) (f₂ : y ≫ p₂ = yp₂) :
    pullHom ((pullObjComp g p₁ gp₁ e₁ M₁).inv ≫ φ ≫ (pullObjComp g p₂ gp₂ e₂ M₂).hom)
        d y y hd hd =
      (pullObjComp y p₁ yp₁ f₁ M₁).inv ≫ pullHom φ d yp₁ yp₂ k₁ k₂ ≫
        (pullObjComp y p₂ yp₂ f₂ M₂).hom := by
  rw [pullHom_comp (pullObjComp g p₁ gp₁ e₁ M₁).inv (φ ≫ (pullObjComp g p₂ gp₂ e₂ M₂).hom)
      d y yp₁ y hd k₁ hd,
    pullHom_comp φ (pullObjComp g p₂ gp₂ e₂ M₂).hom d yp₁ yp₂ y k₁ k₂ hd,
    pullHom_pullObjComp_inv p₁ g gp₁ e₁ M₁ d y yp₁ hd k₁ f₁,
    pullHom_pullObjComp_hom p₂ g gp₂ e₂ M₂ d y yp₂ hd k₂ f₂]

end Coherence

/-! ### Descent data -/

section DescentData

/-- The transitions of the canonical descent datum of an object in terms of the
comparisons `pullObjComp`. -/
theorem ofObj_hom {T : C} {𝒱 : PreZeroHypercover.{w₁} T}
    (M : F.obj (.mk (op T))) {Y : C} (q : Y ⟶ T) {i₁ i₂ : 𝒱.I₀} (f₁ : Y ⟶ 𝒱.X i₁) (f₂ : Y ⟶ 𝒱.X i₂)
    (h₁ : f₁ ≫ 𝒱.f i₁ = q) (h₂ : f₂ ≫ 𝒱.f i₂ = q) :
    (DescentData.ofObj (f := 𝒱.f) M).hom
        q f₁ f₂ h₁ h₂ =
      (pullObjComp f₁ (𝒱.f i₁) q h₁ M).inv ≫ (pullObjComp f₂ (𝒱.f i₂) q h₂ M).hom :=
  rfl

variable {T T' W : C} {𝒱 : PreZeroHypercover.{w₁} T} {𝒲 : PreZeroHypercover.{w₂} T'}
  {𝒳 : PreZeroHypercover.{w₃} W}

/-- The transitions of a pulled back descent datum in terms of those of the datum. -/
theorem pullFunctor_obj_hom_eq {k : W ⟶ T} (Φ : 𝒳.HomOver 𝒱 k)
    (E : F.DescentData 𝒱.f) {Y : C} (q : Y ⟶ W)
    {j₁ j₂ : 𝒳.I₀} (f₁ : Y ⟶ 𝒳.X j₁) (f₂ : Y ⟶ 𝒳.X j₂) (h₁ : f₁ ≫ 𝒳.f j₁ = q)
    (h₂ : f₂ ≫ 𝒳.f j₂ = q) (q' : Y ⟶ T) (hq' : q ≫ k = q')
    (b₁ : Y ⟶ 𝒱.X (Φ.s₀ j₁)) (b₂ : Y ⟶ 𝒱.X (Φ.s₀ j₂))
    (hb₁ : f₁ ≫ Φ.h₀ j₁ = b₁) (hb₂ : f₂ ≫ Φ.h₀ j₂ = b₂)
    (hq₁ : b₁ ≫ 𝒱.f (Φ.s₀ j₁) = q') (hq₂ : b₂ ≫ 𝒱.f (Φ.s₀ j₂) = q') :
    ((DescentData.pullFunctor F
          (f := 𝒱.f) (p := k) (f' := 𝒳.f) (α := Φ.s₀) (p' := Φ.h₀) Φ.w₀).obj E).hom
        q f₁ f₂ h₁ h₂ =
      (pullObjComp f₁ (Φ.h₀ j₁) b₁ hb₁ (E.obj (Φ.s₀ j₁))).inv ≫
        E.hom q' b₁ b₂ hq₁ hq₂ ≫
          (pullObjComp f₂ (Φ.h₀ j₂) b₂ hb₂ (E.obj (Φ.s₀ j₂))).hom := by
  subst h₁
  exact DescentData.pullFunctorObjHom_eq
    (f := 𝒱.f) (p := k) (f' := 𝒳.f) (α := Φ.s₀) (p' := Φ.h₀) Φ.w₀ E _ f₁ f₂ q' b₁ b₂
    rfl h₂ hq' hb₁ hb₂

/-- The pullbacks of the components of a morphism from a canonical descent datum to a pulled back
descent datum are compatible with the transitions. -/
theorem pullHom_hom_comp_eq {k : W ⟶ T} (Φ : 𝒳.HomOver 𝒱 k)
    (M : F.obj (.mk (op W)))
    (E : F.DescentData 𝒱.f)
    (ε : DescentData.ofObj (f := 𝒳.f) M ⟶
      (DescentData.pullFunctor F
        (f := 𝒱.f) (p := k) (f' := 𝒳.f) (α := Φ.s₀) (p' := Φ.h₀) Φ.w₀).obj E)
    {Y : C} (y : Y ⟶ W) {j₁ j₂ : 𝒳.I₀} (d₁ : Y ⟶ 𝒳.X j₁) (d₂ : Y ⟶ 𝒳.X j₂)
    (hd₁ : d₁ ≫ 𝒳.f j₁ = y) (hd₂ : d₂ ≫ 𝒳.f j₂ = y) (q' : Y ⟶ T) (hq' : y ≫ k = q')
    (b₁ : Y ⟶ 𝒱.X (Φ.s₀ j₁)) (b₂ : Y ⟶ 𝒱.X (Φ.s₀ j₂))
    (hb₁ : d₁ ≫ Φ.h₀ j₁ = b₁) (hb₂ : d₂ ≫ Φ.h₀ j₂ = b₂)
    (hq₁ : b₁ ≫ 𝒱.f (Φ.s₀ j₁) = q') (hq₂ : b₂ ≫ 𝒱.f (Φ.s₀ j₂) = q') :
    pullHom (ε.hom j₁) d₁ y b₁ hd₁ hb₁ ≫ E.hom q' b₁ b₂ hq₁ hq₂ =
      pullHom (ε.hom j₂) d₂ y b₂ hd₂ hb₂ := by
  have hcomm := ε.comm y d₁ d₂ hd₁ hd₂
  have key : ((pullObjComp d₁ (𝒳.f j₁) y hd₁ M).inv ≫
        pullHom (ε.hom j₁) d₁ y b₁ hd₁ hb₁ ≫
          (pullObjComp d₁ (Φ.h₀ j₁) b₁ hb₁ (E.obj (Φ.s₀ j₁))).hom) ≫
      ((pullObjComp d₁ (Φ.h₀ j₁) b₁ hb₁ (E.obj (Φ.s₀ j₁))).inv ≫
        E.hom q' b₁ b₂ hq₁ hq₂ ≫
          (pullObjComp d₂ (Φ.h₀ j₂) b₂ hb₂ (E.obj (Φ.s₀ j₂))).hom) =
      ((pullObjComp d₁ (𝒳.f j₁) y hd₁ M).inv ≫ (pullObjComp d₂ (𝒳.f j₂) y hd₂ M).hom) ≫
        ((pullObjComp d₂ (𝒳.f j₂) y hd₂ M).inv ≫
          pullHom (ε.hom j₂) d₂ y b₂ hd₂ hb₂ ≫
            (pullObjComp d₂ (Φ.h₀ j₂) b₂ hb₂ (E.obj (Φ.s₀ j₂))).hom) := by
    rw [← map_eq_pullHom' (ε.hom j₁) d₁ y b₁ hd₁ hb₁,
      ← map_eq_pullHom' (ε.hom j₂) d₂ y b₂ hd₂ hb₂,
      ← pullFunctor_obj_hom_eq Φ E y d₁ d₂ hd₁ hd₂ q' hq' b₁ b₂ hb₁ hb₂ hq₁ hq₂,
      ← ofObj_hom M y d₁ d₂ hd₁ hd₂]
    exact hcomm
  rw [← cancel_mono (pullObjComp d₂ (Φ.h₀ j₂) b₂ hb₂ (E.obj (Φ.s₀ j₂))).hom,
    ← cancel_epi (pullObjComp d₁ (𝒳.f j₁) y hd₁ M).inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at key
  simpa only [Category.assoc] using key

/-- A family of morphisms between the components of two pulled back descent data is compatible
with their transitions if its pullbacks are. -/
theorem hom_comm_of_pullHom_comm {k : W ⟶ T} (Φ : 𝒳.HomOver 𝒱 k) {k' : W ⟶ T'}
    (Φ' : 𝒳.HomOver 𝒲 k') (E : F.DescentData 𝒱.f)
    (E' : F.DescentData 𝒲.f)
    (φ : ∀ j, pullObj (Φ.h₀ j) (E.obj (Φ.s₀ j)) ⟶ pullObj (Φ'.h₀ j) (E'.obj (Φ'.s₀ j)))
    {Y : C} (y : Y ⟶ W) {j₁ j₂ : 𝒳.I₀} (d₁ : Y ⟶ 𝒳.X j₁) (d₂ : Y ⟶ 𝒳.X j₂)
    (hd₁ : d₁ ≫ 𝒳.f j₁ = y) (hd₂ : d₂ ≫ 𝒳.f j₂ = y)
    (q : Y ⟶ T) (hq : y ≫ k = q) (q' : Y ⟶ T') (hq' : y ≫ k' = q')
    (b₁ : Y ⟶ 𝒱.X (Φ.s₀ j₁)) (b₂ : Y ⟶ 𝒱.X (Φ.s₀ j₂))
    (hb₁ : d₁ ≫ Φ.h₀ j₁ = b₁) (hb₂ : d₂ ≫ Φ.h₀ j₂ = b₂)
    (hq₁ : b₁ ≫ 𝒱.f (Φ.s₀ j₁) = q) (hq₂ : b₂ ≫ 𝒱.f (Φ.s₀ j₂) = q)
    (b₁' : Y ⟶ 𝒲.X (Φ'.s₀ j₁)) (b₂' : Y ⟶ 𝒲.X (Φ'.s₀ j₂))
    (hb₁' : d₁ ≫ Φ'.h₀ j₁ = b₁') (hb₂' : d₂ ≫ Φ'.h₀ j₂ = b₂')
    (hq₁' : b₁' ≫ 𝒲.f (Φ'.s₀ j₁) = q') (hq₂' : b₂' ≫ 𝒲.f (Φ'.s₀ j₂) = q')
    (key : pullHom (φ j₁) d₁ b₁ b₁' hb₁ hb₁' ≫ E'.hom q' b₁' b₂' hq₁' hq₂' =
      E.hom q b₁ b₂ hq₁ hq₂ ≫ pullHom (φ j₂) d₂ b₂ b₂' hb₂ hb₂') :
    (F.map d₁.op.toLoc).toFunctor.map (φ j₁) ≫
        ((DescentData.pullFunctor F
            (f := 𝒲.f) (p := k') (f' := 𝒳.f) (α := Φ'.s₀) (p' := Φ'.h₀) Φ'.w₀).obj E').hom
          y d₁ d₂ hd₁ hd₂ =
      ((DescentData.pullFunctor F
            (f := 𝒱.f) (p := k) (f' := 𝒳.f) (α := Φ.s₀) (p' := Φ.h₀) Φ.w₀).obj E).hom
          y d₁ d₂ hd₁ hd₂ ≫
        (F.map d₂.op.toLoc).toFunctor.map (φ j₂) := by
  have key₂ : ((pullObjComp d₁ (Φ.h₀ j₁) b₁ hb₁ (E.obj (Φ.s₀ j₁))).inv ≫
        pullHom (φ j₁) d₁ b₁ b₁' hb₁ hb₁' ≫
          (pullObjComp d₁ (Φ'.h₀ j₁) b₁' hb₁' (E'.obj (Φ'.s₀ j₁))).hom) ≫
      ((pullObjComp d₁ (Φ'.h₀ j₁) b₁' hb₁' (E'.obj (Φ'.s₀ j₁))).inv ≫
        E'.hom q' b₁' b₂' hq₁' hq₂' ≫
          (pullObjComp d₂ (Φ'.h₀ j₂) b₂' hb₂' (E'.obj (Φ'.s₀ j₂))).hom) =
      ((pullObjComp d₁ (Φ.h₀ j₁) b₁ hb₁ (E.obj (Φ.s₀ j₁))).inv ≫
        E.hom q b₁ b₂ hq₁ hq₂ ≫
          (pullObjComp d₂ (Φ.h₀ j₂) b₂ hb₂ (E.obj (Φ.s₀ j₂))).hom) ≫
      ((pullObjComp d₂ (Φ.h₀ j₂) b₂ hb₂ (E.obj (Φ.s₀ j₂))).inv ≫
        pullHom (φ j₂) d₂ b₂ b₂' hb₂ hb₂' ≫
          (pullObjComp d₂ (Φ'.h₀ j₂) b₂' hb₂' (E'.obj (Φ'.s₀ j₂))).hom) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (pullHom (φ j₁) d₁ b₁ b₁' hb₁ hb₁'), key, Category.assoc]
  rw [← map_eq_pullHom' (φ j₁) d₁ b₁ b₁' hb₁ hb₁',
    ← map_eq_pullHom' (φ j₂) d₂ b₂ b₂' hb₂ hb₂'] at key₂
  rwa [pullFunctor_obj_hom_eq Φ' E' y d₁ d₂ hd₁ hd₂ q' hq' b₁' b₂' hb₁' hb₂' hq₁' hq₂',
    pullFunctor_obj_hom_eq Φ E y d₁ d₂ hd₁ hd₂ q hq b₁ b₂ hb₁ hb₂ hq₁ hq₂]

end DescentData

end CategoryTheory.Pseudofunctor

end
