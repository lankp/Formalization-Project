/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeMapChartFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleEtaleBaseChangeUnitSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFMapCompChartFormula
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionGenerators
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesFlatBaseChange
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators

/-!
# The base change map of modules on étale charts

Let `g' ≫ f = f' ≫ g` be a commutative square of algebraic spaces, with `f : X ⟶ Y` and
`g : Y' ⟶ Y`, and let `F` be an `𝒪_X`-module. The base change map `g^* f_* F ⟶ f'_* (g')^* F` is
described on the sections over étale charts.

## Main results

* `AlgebraicGeometry.Space.unit_comp_map_moduleBaseChangeMap_app`: the transpose
  `f_* F ⟶ g_* f'_* (g')^* F` of the base change map.
* `AlgebraicGeometry.Space.modulePushforwardCounitApp_moduleBaseChangeMap_unitSection`: the base
  change map carries the section of `g^* f_* F` that a section `s` of `f_* F` defines to the section
  of `f'_* (g')^* F` that `s` defines through `(g')^* F`.

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Transport

variable {X Y : AlgebraicSpaces B S hS}

/-- The counit of the direct image along `k₂ = k₁`, on the transport of a morphism `ψ : N ⟶ k₁_* F`,
is the counit of the direct image along `k₁` on `ψ`. -/
private theorem modulePushforwardCounitApp_comp_eqToHom {k₁ k₂ : X ⟶ Y} (h : k₁ = k₂)
    (F : Modules.{u, u} B S hS X.1 X.2) {N : Modules.{u, u} B S hS Y.1 Y.2}
    (ψ : N ⟶ (modulePushforward B S hS k₁).obj F) {U : SmallEtale B S hS X.1}
    {V : SmallEtale B S hS Y.1}
    (g₁ g₂ : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (hg : g₂ = g₁) (c₁ : U.1.hom ≫ k₁.hom = yoneda.map g₁ ≫ V.1.hom)
    (c₂ : U.1.hom ≫ k₂.hom = yoneda.map g₂ ≫ V.1.hom) (s : N.val.obj (op V)) :
    modulePushforwardCounitApp B S hS k₂ F ⟨U, V, g₂, c₂⟩
        ((ψ ≫ eqToHom (congrArg (fun k : X ⟶ Y ↦ (modulePushforward B S hS k).obj F) h)).val.app
          (op V) s) =
      modulePushforwardCounitApp B S hS k₁ F ⟨U, V, g₁, c₁⟩ (ψ.val.app (op V) s) := by
  subst h hg
  simp

/-- The values of the morphism along `f` that a morphism `G ⟶ f_* F` defines. -/
theorem modulePushforwardHomFMap_app (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (φ : G ⟶ (modulePushforward B S hS f).obj F)
    (D : ChartDiagram B S hS X.1 Y.1 f.hom) (s : G.val.obj (op D.V)) :
    (modulePushforwardHomFMap B S hS f F G φ).app D s =
      modulePushforwardCounitApp B S hS f F D (φ.val.app (op D.V) s) := rfl

/-- The pullback of a section `s` of `N` is the counit of the direct image on the image of `s` under
the unit `N ⟶ f_* f^* N`. -/
private theorem modulePullbackUnitSection_eq (f : X ⟶ Y) (N : Modules.{u, u} B S hS Y.1 Y.2)
    (D : ChartDiagram B S hS X.1 Y.1 f.hom) (s : N.val.obj (op D.V)) :
    modulePullbackUnitSection B S hS f N D s = modulePushforwardCounitApp B S hS f
      ((modulePullback B S hS f).obj N) D
        (((modulePullbackAdjunction B S hS f).unit.app N).val.app (op D.V) s) :=
  rfl

/-- The identity morphism of modules on sections. -/
private theorem id_val_app_apply' (N : Modules.{u, u} B S hS Y.1 Y.2) (V :
    (SmallEtale B S hS Y.1)ᵒᵖ)
    (s : N.val.obj V) : (𝟙 N : N ⟶ N).val.app V s = s := rfl

end Transport

section CompOfIso

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The value of the composite of two morphisms of modules along `f` and `g` at a composite chart
diagram, in terms of the morphism to the direct image along `f ≫ g`. -/
private theorem ModuleFMap.compOfIso_app_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1} {W : SmallEtale B S hS Z.1}
    (a : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (b : (SmallEtale.toOver B S hS Y.1).obj V ⟶ (SmallEtale.toOver B S hS Z.1).obj W)
    (ha : U.1.hom ≫ f.hom = yoneda.map a ≫ V.1.hom)
    (hb : V.1.hom ≫ g.hom = yoneda.map b ≫ W.1.hom)
    (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (H : Modules.{u, u} B S hS Z.1 Z.2)
    (ξ : ModuleFMap B S hS g G H) (η : ModuleFMap B S hS f F G)
    (ι : modulePushforward B S hS f ⋙ modulePushforward B S hS g ≅
      modulePushforward B S hS (f ≫ g)) (s : H.val.obj (op W)) :
    (ModuleFMap.compOfIso B S hS f g F G H ξ η ι).app (ChartDiagram.comp B S hS f g a b ha hb) s =
      modulePushforwardCounitApp B S hS (f ≫ g) F
        ⟨U, W, a ≫ b, (ChartDiagram.comp B S hS f g a b ha hb).comm⟩
        ((moduleFMapCompHom B S hS f g F G H ξ η ι).val.app (op W) s) := rfl

end CompOfIso

section Abstract

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- Let `β : G ⋙ L₂ ⟶ L₁ ⋙ H` be the mate of `α : R₁ ⋙ G ⟶ H ⋙ R₂`. Then the transpose of `β` is `G`
of the unit of `L₁ ⊣ R₁` followed by `α`. -/
theorem unit_comp_map_mateEquiv_symm_app {A : Type u₁} {B' : Type u₂} {C : Type u₃}
    {D : Type u₄} [Category.{v₁} A] [Category.{v₂} B'] [Category.{v₃} C] [Category.{v₄} D]
    {G : A ⥤ C} {H : B' ⥤ D} {L₁ : A ⥤ B'} {R₁ : B' ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : R₁ ⋙ G ⟶ H ⋙ R₂) (β : G ⋙ L₂ ⟶ L₁ ⋙ H)
    (hβ : β = (mateEquiv adj₁ adj₂).symm (TwoSquare.mk _ _ _ _ α)) (c : A) :
    adj₂.unit.app (G.obj c) ≫ R₂.map (β.app c) = G.map (adj₁.unit.app c) ≫ α.app (L₁.obj c) := by
  subst hβ
  exact (unit_mateEquiv_symm adj₁ adj₂ (TwoSquare.mk _ _ _ _ α) c).symm

/-- A composite that ends with the inverse of an isomorphism, followed by the isomorphism. -/
private theorem comp_comp_inv_comp_hom {C : Type u₃} [Category.{v₃} C] {W X Y Z : C} (x : W ⟶ X)
    (e : X ⟶ Z) (c : Y ≅ Z) : (x ≫ e ≫ c.inv) ≫ c.hom = x ≫ e := by
  simp

/-- If `a = b ≫ c` and `c ≫ d = e ≫ k`, then `a ≫ d = (b ≫ e) ≫ k`. -/
private theorem comp_eq_of_eq_comp_of_comp_eq {C : Type u₃} [Category.{v₃} C] {P Q R T Z : C}
    {a : P ⟶ R} {b : P ⟶ Q} {c : Q ⟶ R} {d : R ⟶ Z} {e : Q ⟶ T} {k : T ⟶ Z}
    (h1 : a = b ≫ c) (h2 : c ≫ d = e ≫ k) : a ≫ d = (b ≫ e) ≫ k := by
  rw [h1, Category.assoc, h2, Category.assoc]

/-- If `m = a ≫ b ≫ c` and `(a ≫ b) ≫ c = n`, then `m = n`. -/
private theorem eq_of_eq_assoc {C : Type u₃} [Category.{v₃} C] {P Q R T : C} {m : P ⟶ T}
    {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ T} {n : P ⟶ T} (h1 : m = a ≫ b ≫ c)
    (h2 : (a ≫ b) ≫ c = n) : m = n := by
  rw [h1, ← Category.assoc, h2]

end Abstract

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (comm : g' ≫ f = f' ≫ g) (F : Modules.{u, u} B S hS X.1 X.2)

/-- The transpose of the base change map under `g^* ⊣ g_*` is `f_*` of the unit of `(g')^* ⊣ g'_*`
followed by the comparison of the two composite direct images. -/
theorem unit_comp_map_moduleBaseChangeMap_app :
    (modulePullbackAdjunction B S hS g).unit.app ((modulePushforward B S hS f).obj F) ≫
        (modulePushforward B S hS g).map ((moduleBaseChangeMap f g f' g' comm).app F) =
      (modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS g').unit.app F) ≫
        (modulePushforwardSquareComparison B S hS g' f' f g comm).app
          ((modulePullback B S hS g').obj F) :=
  unit_comp_map_mateEquiv_symm_app (modulePullbackAdjunction B S hS g')
    (modulePullbackAdjunction B S hS g) (modulePushforwardSquareComparison B S hS g' f' f g comm)
    (moduleBaseChangeMap f g f' g' comm) rfl F

/-- The composite of the morphisms along `q` and `p` that `a : H ⟶ q_* G` and `b : G ⟶ p_* M` define
corresponds to `a` followed by `q_* b` and the isomorphism of direct images. -/
theorem moduleFMapCompHom_modulePushforwardHomFMap {P Q R : AlgebraicSpaces B S hS}
    (p : P ⟶ Q) (q : Q ⟶ R) (M : Modules.{u, u} B S hS P.1 P.2)
    (G : Modules.{u, u} B S hS Q.1 Q.2) (H : Modules.{u, u} B S hS R.1 R.2)
    (a : H ⟶ (modulePushforward B S hS q).obj G) (b : G ⟶ (modulePushforward B S hS p).obj M)
    (ι : modulePushforward B S hS p ⋙ modulePushforward B S hS q ≅
      modulePushforward B S hS (p ≫ q)) :
    moduleFMapCompHom B S hS p q M G H (modulePushforwardHomFMap B S hS q G H a)
        (modulePushforwardHomFMap B S hS p M G b) ι =
      a ≫ (modulePushforward B S hS q).map b ≫ ι.hom.app M := by
  rw [moduleFMapCompHom_eq, moduleFMapHom_modulePushforwardHomFMap B S hS,
    moduleFMapHom_modulePushforwardHomFMap B S hS]

/-- The counits of the direct images along `p` and `q`, applied one after the other, are the counit
of the direct image along `p ≫ q`, for morphisms `x : H ⟶ q_* G` and `y : G ⟶ p_* M`. -/
private theorem modulePushforwardCounitApp_counitApp {P Q R : AlgebraicSpaces B S hS} (p : P ⟶ Q)
    (q : Q ⟶ R) {T : SmallEtale B S hS P.1} {V : SmallEtale B S hS Q.1} {W : SmallEtale B S hS R.1}
    (c : (SmallEtale.toOver B S hS P.1).obj T ⟶ (SmallEtale.toOver B S hS Q.1).obj V)
    (d : (SmallEtale.toOver B S hS Q.1).obj V ⟶ (SmallEtale.toOver B S hS R.1).obj W)
    (hc : T.1.hom ≫ p.hom = yoneda.map c ≫ V.1.hom)
    (hd : V.1.hom ≫ q.hom = yoneda.map d ≫ W.1.hom) (M : Modules.{u, u} B S hS P.1 P.2)
    {G : Modules.{u, u} B S hS Q.1 Q.2} {H : Modules.{u, u} B S hS R.1 R.2}
    (x : H ⟶ (modulePushforward B S hS q).obj G) (y : G ⟶ (modulePushforward B S hS p).obj M)
    {z : H ⟶ (modulePushforward B S hS (p ≫ q)).obj M}
    (hz : x ≫ (modulePushforward B S hS q).map y ≫
      (modulePushforwardCompIso B S hS p q).hom.app M = z) (s : H.val.obj (op W)) :
    modulePushforwardCounitApp B S hS p M ⟨T, V, c, hc⟩ (y.val.app (op V)
        (modulePushforwardCounitApp B S hS q G ⟨V, W, d, hd⟩ (x.val.app (op W) s))) =
      modulePushforwardCounitApp B S hS (p ≫ q) M
        ⟨T, W, c ≫ d, (ChartDiagram.comp B S hS p q c d hc hd).comm⟩ (z.val.app (op W) s) := by
  subst hz
  have h₁ := ModuleFMap.compOfIso_app B S hS p q c d hc hd M G H
    (modulePushforwardHomFMap B S hS q G H x) (modulePushforwardHomFMap B S hS p M G y)
    (modulePushforwardCompIso B S hS p q)
    (moduleSheafFunctor_map_modulePushforwardCompIso_hom_app B S hS p q M) s
  have h₂ := ModuleFMap.compOfIso_app_comp p q c d hc hd M G H
    (modulePushforwardHomFMap B S hS q G H x) (modulePushforwardHomFMap B S hS p M G y)
    (modulePushforwardCompIso B S hS p q) s
  have h₃ := congrArg (fun m : H ⟶ (modulePushforward B S hS (p ≫ q)).obj M ↦
      modulePushforwardCounitApp B S hS (p ≫ q) M
        ⟨T, W, c ≫ d, (ChartDiagram.comp B S hS p q c d hc hd).comm⟩ (m.val.app (op W) s))
    (moduleFMapCompHom_modulePushforwardHomFMap p q M G H x y (modulePushforwardCompIso B S hS p q))
  have h₄ := (modulePushforwardHomFMap_app p M G y ⟨T, V, c, hc⟩ _).trans
    (congrArg (fun z ↦ modulePushforwardCounitApp B S hS p M ⟨T, V, c, hc⟩ (y.val.app (op V) z))
      (modulePushforwardHomFMap_app q G H x ⟨V, W, d, hd⟩ s))
  exact h₄.symm.trans (h₁.symm.trans (h₂.trans h₃))

/-- The comparison of the two composite direct images around a commutative square, as a
composite. -/
private theorem modulePushforwardSquareComparison_def :
    modulePushforwardSquareComparison B S hS g' f' f g comm =
      (modulePushforwardCompIso B S hS g' f).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm) ≫
        (modulePushforwardCompIso B S hS f' g).inv :=
  rfl

/-- The comparison of the two composite direct images around the square, followed by the isomorphism
with `(f' ≫ g)_*`, is the isomorphism with `(g' ≫ f)_*` followed by the transport along
`g' ≫ f = f' ≫ g`. -/
private theorem modulePushforwardSquareComparison_app_comp_compIso
    (K : Modules.{u, u} B S hS X'.1 X'.2) :
    (modulePushforwardSquareComparison B S hS g' f' f g comm).app K ≫
        (modulePushforwardCompIso B S hS f' g).hom.app K =
      (modulePushforwardCompIso B S hS g' f).hom.app K ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ (modulePushforward B S hS k).obj K) comm) := by
  have h1 : (modulePushforwardSquareComparison B S hS g' f' f g comm).app K =
      (modulePushforwardCompIso B S hS g' f).hom.app K ≫
        ((eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm)).app K ≫
          (modulePushforwardCompIso B S hS f' g).inv.app K) :=
    (NatTrans.congr_app (modulePushforwardSquareComparison_def f g f' g' comm) K).trans
      ((NatTrans.comp_app _ _ _).trans (congrArg (_ ≫ ·) (NatTrans.comp_app _ _ _)))
  have h2 : (eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm)).app K =
      eqToHom (congrArg (fun k : X' ⟶ Y ↦ (modulePushforward B S hS k).obj K) comm) :=
    eqToHom_app _ _
  rw [h1, h2]
  exact comp_comp_inv_comp_hom _ _ ((modulePushforwardCompIso B S hS f' g).app K)

/-- The transpose of the base change map, followed by the isomorphism with `(f' ≫ g)_*`, is `f_*` of
the unit of `(g')^* ⊣ g'_*` followed by the isomorphism with `(g' ≫ f)_*` and the transport along
`g' ≫ f = f' ≫ g`. -/
private theorem unit_comp_map_moduleBaseChangeMap_comp_compIso :
    ((modulePullbackAdjunction B S hS g).unit.app ((modulePushforward B S hS f).obj F) ≫
        (modulePushforward B S hS g).map ((moduleBaseChangeMap f g f' g' comm).app F)) ≫
        (modulePushforwardCompIso B S hS f' g).hom.app ((modulePullback B S hS g').obj F) =
      ((modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS g').unit.app F) ≫
        (modulePushforwardCompIso B S hS g' f).hom.app ((modulePullback B S hS g').obj F)) ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦
          (modulePushforward B S hS k).obj ((modulePullback B S hS g').obj F)) comm) :=
  comp_eq_of_eq_comp_of_comp_eq (unit_comp_map_moduleBaseChangeMap_app f g f' g' comm F)
    (modulePushforwardSquareComparison_app_comp_compIso f g f' g' comm
      ((modulePullback B S hS g').obj F))

variable {f g f' g'} in
/-- Let `T`, `W`, `U'` and `V` be étale charts of `X'`, `X`, `Y'` and `Y`, with morphisms
`a : T ⟶ W` over `g'`, `b : W ⟶ V` over `f`, `c : T ⟶ U'` over `f'` and `d : U' ⟶ V` over `g` such
that `a ≫ b = c ≫ d`. Let `s` be a section of `f_* F` over `V`. The base change map carries the
pullback of `s` to `U'` to a section of `f'_* (g')^* F` whose value on `T` is the pullback along `a`
of the value of `s` on `W`. -/
theorem modulePushforwardCounitApp_moduleBaseChangeMap_unitSection
    {T : SmallEtale B S hS X'.1} {W : SmallEtale B S hS X.1} {U' : SmallEtale B S hS Y'.1}
    {V : SmallEtale B S hS Y.1}
    (a : (SmallEtale.toOver B S hS X'.1).obj T ⟶ (SmallEtale.toOver B S hS X.1).obj W)
    (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (c : (SmallEtale.toOver B S hS X'.1).obj T ⟶ (SmallEtale.toOver B S hS Y'.1).obj U')
    (d : (SmallEtale.toOver B S hS Y'.1).obj U' ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (ha : T.1.hom ≫ g'.hom = yoneda.map a ≫ W.1.hom)
    (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom)
    (hc : T.1.hom ≫ f'.hom = yoneda.map c ≫ U'.1.hom)
    (hd : U'.1.hom ≫ g.hom = yoneda.map d ≫ V.1.hom) (habcd : a ≫ b = c ≫ d)
    (s : ((modulePushforward B S hS f).obj F).val.obj (op V)) :
    modulePushforwardCounitApp B S hS f' ((modulePullback B S hS g').obj F) ⟨T, U', c, hc⟩
        (((moduleBaseChangeMap f g f' g' comm).app F).val.app (op U')
          (modulePullbackUnitSection B S hS g ((modulePushforward B S hS f).obj F)
            ⟨U', V, d, hd⟩ s)) =
      modulePullbackUnitSection B S hS g' F ⟨T, W, a, ha⟩
        (modulePushforwardCounitApp B S hS f F ⟨W, V, b, hb⟩ s) := by
  have h₁ := modulePushforwardCounitApp_counitApp f' g c d hc hd ((modulePullback B S hS g').obj F)
    ((modulePullbackAdjunction B S hS g).unit.app ((modulePushforward B S hS f).obj F))
    ((moduleBaseChangeMap f g f' g' comm).app F)
    (eq_of_eq_assoc rfl (unit_comp_map_moduleBaseChangeMap_comp_compIso f g f' g' comm F)) s
  have h₂ := modulePushforwardCounitApp_counitApp g' f a b ha hb ((modulePullback B S hS g').obj F)
    (𝟙 ((modulePushforward B S hS f).obj F)) ((modulePullbackAdjunction B S hS g').unit.app F)
    (Category.id_comp ((modulePushforward B S hS f).map
        ((modulePullbackAdjunction B S hS g').unit.app F) ≫
      (modulePushforwardCompIso B S hS g' f).hom.app ((modulePullback B S hS g').obj F))) s
  have h₃ := modulePushforwardCounitApp_comp_eqToHom comm ((modulePullback B S hS g').obj F)
    ((modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS g').unit.app F) ≫
      (modulePushforwardCompIso B S hS g' f).hom.app ((modulePullback B S hS g').obj F))
    (a ≫ b) (c ≫ d) habcd.symm (ChartDiagram.comp B S hS g' f a b ha hb).comm
    (ChartDiagram.comp B S hS f' g c d hc hd).comm s
  have e₁ := congrArg (fun y ↦ modulePushforwardCounitApp B S hS f'
      ((modulePullback B S hS g').obj F) ⟨T, U', c, hc⟩
        (((moduleBaseChangeMap f g f' g' comm).app F).val.app (op U') y))
    (modulePullbackUnitSection_eq g ((modulePushforward B S hS f).obj F) ⟨U', V, d, hd⟩ s)
  have e₂ := (modulePullbackUnitSection_eq g' F ⟨T, W, a, ha⟩
    (modulePushforwardCounitApp B S hS f F ⟨W, V, b, hb⟩ s)).trans (congrArg (fun y ↦
      modulePushforwardCounitApp B S hS g' ((modulePullback B S hS g').obj F) ⟨T, W, a, ha⟩
        (((modulePullbackAdjunction B S hS g').unit.app F).val.app (op W)
          (modulePushforwardCounitApp B S hS f F ⟨W, V, b, hb⟩ y)))
      (id_val_app_apply' ((modulePushforward B S hS f).obj F) (op V) s).symm)
  exact ((e₁.trans h₁).trans h₃).trans (h₂.symm.trans e₂.symm)

end Square

end AlgebraicGeometry.Space
