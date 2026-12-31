/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Descent/SingletonCoalgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent data and coalgebras for one morphism

Let `F` be a pseudofunctor from `Cᵒᵖ` to categories, `f : X ⟶ S` a morphism and `p₁`, `p₂` the
projections of a chosen pullback of `f` with itself. Let `f^*` and `p₁^*` have right adjoints
`f_*` and `(p₁)_*`.

## Main definitions

* `CategoryTheory.Pseudofunctor.descentSquare`: the isomorphism `p₁^* f^* ⟶ p₂^* f^*`.
* `CategoryTheory.Pseudofunctor.descentComparison`: the same for morphisms `f₁`, `f₂` to `X` with
  the same composite to `S`; it is the transition morphism of the descent datum of an object over
  `S`.
* `CategoryTheory.Pseudofunctor.descentBaseChange`: the base change morphism
  `f^* f_* ⟶ (p₁)_* p₂^*`.

## Main results

* `CategoryTheory.Pseudofunctor.descentSquareApp_comm_iff`,
  `CategoryTheory.Pseudofunctor.coalgebra_of_descentSquareApp_comm`: the condition on a morphism
  of descent data and the condition on a morphism of coalgebras for `f^* f_*`.
* `CategoryTheory.Pseudofunctor.bijective_toDescentData_map_of_bijective_comparison_map`: if the
  comparison functor to coalgebras is bijective on morphisms `M ⟶ N`, then so is the functor to
  descent data.
-/

@[expose] public section

universe t v' v u' u

namespace CategoryTheory

open Opposite Bicategory Limits Pseudofunctor.LocallyDiscreteOpToCat

namespace Pseudofunctor

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {X S : C} {f : X ⟶ S} (sq : ChosenPullback f f)

section

/-- The isomorphism `p₁^* f^* ≅ p^*`, for `p = p₁ ≫ f`. -/
noncomputable def descentPullbackIso₁ :
    F.map sq.p.op.toLoc ≅ F.map f.op.toLoc ≫ F.map sq.p₁.op.toLoc :=
  F.mapComp' f.op.toLoc sq.p₁.op.toLoc sq.p.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, sq.hp₁])

/-- The isomorphism `p₂^* f^* ≅ p^*`, for `p = p₂ ≫ f`. -/
noncomputable def descentPullbackIso₂ :
    F.map sq.p.op.toLoc ≅ F.map f.op.toLoc ≫ F.map sq.p₂.op.toLoc :=
  F.mapComp' f.op.toLoc sq.p₂.op.toLoc sq.p.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, sq.hp₂])

/-- The isomorphism `p₁^* f^* ⟶ p₂^* f^*` as a natural transformation. -/
noncomputable def descentSquare :
    (F.map f.op.toLoc).toFunctor ⋙ (F.map sq.p₁.op.toLoc).toFunctor ⟶
      (F.map f.op.toLoc).toFunctor ⋙ (F.map sq.p₂.op.toLoc).toFunctor :=
  (Cat.Hom.toNatIso (descentPullbackIso₁ sq)).inv ≫
    (Cat.Hom.toNatIso (descentPullbackIso₂ sq)).hom

/-- The morphism `p₁^* (f^* M) ⟶ p₂^* (f^* M)`. -/
noncomputable def descentSquareApp (M : F.obj (.mk (op S))) :
    (F.map sq.p₁.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj M) ⟶
      (F.map sq.p₂.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj M) :=
  (descentPullbackIso₁ sq).inv.toNatTrans.app M ≫ (descentPullbackIso₂ sq).hom.toNatTrans.app M

/-- The component of `descentSquare` at `M` is `descentSquareApp`. -/
@[simp]
lemma descentSquare_app (M : F.obj (.mk (op S))) :
    (descentSquare sq).app M = descentSquareApp sq M := rfl

/-- The morphism `p₁^* (f^* M) ⟶ p₂^* (f^* M)` is natural in `M`. -/
@[reassoc]
lemma descentSquareApp_naturality {M N : F.obj (.mk (op S))} (α : M ⟶ N) :
    (F.map sq.p₁.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map α) ≫
        descentSquareApp sq N =
      descentSquareApp sq M ≫
        (F.map sq.p₂.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map α) :=
  (descentSquare sq).naturality α

end

section BaseChange

variable {Rf : F.obj (.mk (op X)) ⥤ F.obj (.mk (op S))}
  (adj : (F.map f.op.toLoc).toFunctor ⊣ Rf)
  {Rp : F.obj (.mk (op sq.pullback)) ⥤ F.obj (.mk (op X))}
  (adjp : (F.map sq.p₁.op.toLoc).toFunctor ⊣ Rp)

/-- The base change morphism `f^* f_* ⟶ (p₁)_* p₂^*`, the mate of `p₁^* f^* ⟶ p₂^* f^*`. -/
noncomputable def descentBaseChange :
    Rf ⋙ (F.map f.op.toLoc).toFunctor ⟶
      (F.map sq.p₂.op.toLoc).toFunctor ⋙ Rp :=
  mateEquiv adj adjp (descentSquare sq)

/-- The unit of `f^* ⊣ f_*` followed by the base change morphism is the unit of `p₁^* ⊣ (p₁)_*`
followed by the direct image of `p₁^* (f^* M) ⟶ p₂^* (f^* M)`. -/
lemma unit_descentBaseChange (M : F.obj (.mk (op S))) :
    (F.map f.op.toLoc).toFunctor.map (adj.unit.app M) ≫
        (descentBaseChange sq adj adjp).app _ =
      adjp.unit.app _ ≫ Rp.map (descentSquareApp sq M) :=
  unit_mateEquiv adj adjp (descentSquare sq) M

end BaseChange

section DescentData

variable {ι : Type t}

/-- The morphism `f₁^* (f^* M) ⟶ f₂^* (f^* M)` for morphisms `f₁`, `f₂ : Y ⟶ X` with the same
composite `q` to `S`. -/
noncomputable def descentComparison (M : F.obj (.mk (op S))) ⦃Y : C⦄ (q : Y ⟶ S)
    (f₁ f₂ : Y ⟶ X) (hf₁ : f₁ ≫ f = q) (hf₂ : f₂ ≫ f = q) :
    (F.map f₁.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj M) ⟶
      (F.map f₂.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj M) :=
  (F.mapComp' f.op.toLoc f₁.op.toLoc q.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app M ≫
    (F.mapComp' f.op.toLoc f₂.op.toLoc q.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app M

/-- For the projections `p₁` and `p₂` the morphism `descentComparison` is `descentSquareApp`. -/
lemma descentSquareApp_eq_descentComparison (M : F.obj (.mk (op S))) :
    descentSquareApp sq M = descentComparison M sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ := rfl

/-- The transition morphisms of the descent datum of `M` for a constant family are the morphisms
`descentComparison`. -/
lemma ofObj_hom_eq_descentComparison (M : F.obj (.mk (op S))) ⦃Y : C⦄ (q : Y ⟶ S)
    (i₁ i₂ : ι) (f₁ f₂ : Y ⟶ X) (hf₁ : f₁ ≫ f = q) (hf₂ : f₂ ≫ f = q) :
    (DescentData.ofObj (f := fun _ : ι ↦ f) M).hom (i₁ := i₁) (i₂ := i₂) q f₁ f₂ hf₁ hf₂ =
      descentComparison M q f₁ f₂ hf₁ hf₂ := rfl

/-- The morphism `descentComparison` is compatible with pullback. -/
lemma pullHom_descentComparison (M : F.obj (.mk (op S))) ⦃Y' Y : C⦄ (g : Y' ⟶ Y)
    (q : Y ⟶ S) (q' : Y' ⟶ S) (hq : g ≫ q = q')
    (f₁ f₂ : Y ⟶ X) (hf₁ : f₁ ≫ f = q) (hf₂ : f₂ ≫ f = q)
    (gf₁ gf₂ : Y' ⟶ X) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (descentComparison M q f₁ f₂ hf₁ hf₂) g gf₁ gf₂ hgf₁ hgf₂ =
      descentComparison M q' gf₁ gf₂ (by rw [← hgf₁, Category.assoc, hf₁, hq])
        (by rw [← hgf₂, Category.assoc, hf₂, hq]) := by
  simp only [descentComparison, pullHom, Functor.map_comp, Category.assoc,
    F.mapComp'₀₁₃_inv_app f.op.toLoc f₁.op.toLoc g.op.toLoc q.op.toLoc
      gf₁.op.toLoc q'.op.toLoc (by grind) (by grind) (by grind),
    F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app f.op.toLoc f₂.op.toLoc g.op.toLoc
      q.op.toLoc gf₂.op.toLoc q'.op.toLoc (by grind) (by grind) (by grind)]

end DescentData

section Coalgebra

variable {Rf : F.obj (.mk (op X)) ⥤ F.obj (.mk (op S))}
  (adj : (F.map f.op.toLoc).toFunctor ⊣ Rf)
  {Rp : F.obj (.mk (op sq.pullback)) ⥤ F.obj (.mk (op X))}
  (adjp : (F.map sq.p₁.op.toLoc).toFunctor ⊣ Rp)

/-- A morphism `ψ : f^* M ⟶ f^* N` is compatible with `p₁^* f^* ⟶ p₂^* f^*` if and only if it
satisfies the condition on a morphism of coalgebras for `f^* f_*` after composition with the base
change morphism. -/
lemma descentSquareApp_comm_iff {M N : F.obj (.mk (op S))}
    (ψ : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N) :
    ((F.map sq.p₁.op.toLoc).toFunctor.map ψ ≫ descentSquareApp sq N =
        descentSquareApp sq M ≫ (F.map sq.p₂.op.toLoc).toFunctor.map ψ) ↔
      ((F.map f.op.toLoc).toFunctor.map (adj.unit.app M) ≫
          (F.map f.op.toLoc).toFunctor.map (Rf.map ψ)) ≫
          (descentBaseChange sq adj adjp).app ((F.map f.op.toLoc).toFunctor.obj N) =
        (ψ ≫ (F.map f.op.toLoc).toFunctor.map (adj.unit.app N)) ≫
          (descentBaseChange sq adj adjp).app ((F.map f.op.toLoc).toFunctor.obj N) := by
  have hnat := (descentBaseChange sq adj adjp).naturality ψ
  dsimp at hnat
  rw [← (adjp.homEquiv _ _).apply_eq_iff_eq, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit, ← unit_descentBaseChange sq adj adjp N,
    ← unit_descentBaseChange sq adj adjp M, Category.assoc, ← hnat]
  simp only [Category.assoc]
  exact eq_comm

/-- If the base change morphism is a monomorphism at `f^* N`, then a morphism `f^* M ⟶ f^* N` that
is compatible with `p₁^* f^* ⟶ p₂^* f^*` is a morphism of coalgebras for `f^* f_*`. -/
lemma coalgebra_of_descentSquareApp_comm {M N : F.obj (.mk (op S))}
    (ψ : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N)
    (hmono : Mono ((descentBaseChange sq adj adjp).app
      ((F.map f.op.toLoc).toFunctor.obj N)))
    (hψ : (F.map sq.p₁.op.toLoc).toFunctor.map ψ ≫ descentSquareApp sq N =
      descentSquareApp sq M ≫ (F.map sq.p₂.op.toLoc).toFunctor.map ψ) :
    (F.map f.op.toLoc).toFunctor.map (adj.unit.app M) ≫
        (F.map f.op.toLoc).toFunctor.map (Rf.map ψ) =
      ψ ≫ (F.map f.op.toLoc).toFunctor.map (adj.unit.app N) :=
  (cancel_mono _).mp ((descentSquareApp_comm_iff sq adj adjp ψ).1 hψ)

include adjp in
/-- Let the base change morphism be a monomorphism at `f^* N`. If the comparison functor to
coalgebras for `f^* f_*` is bijective on morphisms `M ⟶ N`, then so is the functor to descent data
for `f`. -/
theorem bijective_toDescentData_map_of_bijective_comparison_map
    {ι : Type t} [Unique ι] {M N : F.obj (.mk (op S))}
    (hmono : Mono ((descentBaseChange sq adj adjp).app
      ((F.map f.op.toLoc).toFunctor.obj N)))
    (h : Function.Bijective ((Comonad.comparison adj).map : (M ⟶ N) → _)) :
    Function.Bijective ((F.toDescentData (fun _ : ι ↦ f)).map : (M ⟶ N) → _) := by
  constructor
  · intro α α' hα
    refine h.1 (Comonad.Coalgebra.Hom.ext ?_)
    rw [Comonad.comparison_map_f, Comonad.comparison_map_f]
    exact congrArg (fun φ ↦ DescentData.Hom.hom φ default) hα
  · intro φ
    have hψ : (F.map sq.p₁.op.toLoc).toFunctor.map (DescentData.Hom.hom φ default) ≫
          descentSquareApp sq N =
        descentSquareApp sq M ≫
          (F.map sq.p₂.op.toLoc).toFunctor.map (DescentData.Hom.hom φ default) := by
      rw [descentSquareApp_eq_descentComparison, descentSquareApp_eq_descentComparison,
        ← ofObj_hom_eq_descentComparison (ι := ι) N sq.p default default,
        ← ofObj_hom_eq_descentComparison (ι := ι) M sq.p default default]
      exact φ.comm (q := sq.p) (i₁ := default) (i₂ := default) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂
    obtain ⟨α, hα⟩ := h.2
      { f := DescentData.Hom.hom φ default
        h := coalgebra_of_descentSquareApp_comm sq adj adjp _ hmono hψ }
    refine ⟨α, DescentData.hom_ext fun i ↦ ?_⟩
    obtain rfl := Subsingleton.elim i default
    rw [toDescentData_map_hom]
    exact congrArg Comonad.Coalgebra.Hom.f hα

end Coalgebra

end Pseudofunctor

end CategoryTheory
