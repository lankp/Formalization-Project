/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeHorizontalScaffolding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMate

/-!
# Coherence of the comparisons of inverse images of modules around two squares

The compatibilities between the comparisons `(f ≫ g)^* ≅ g^* ⋙ f^*` of inverse images of modules on
algebraic spaces and the equalities of inverse images given by equal morphisms, which show that the
comparisons of inverse images around two adjacent squares paste to that of the rectangle.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackEq`, `AlgebraicGeometry.Space.modulePullbackCompEqLeft` and
  `AlgebraicGeometry.Space.modulePullbackCompEqRight`: the equalities of inverse images given by
  an equality of morphisms, of the inner factor and of the outer factor of a composite.
* `AlgebraicGeometry.Space.modulePullbackSplit`: the comparison `(f ≫ g)^* ≅ g^* ⋙ f^*`.

## Main results

* `DCAG.CategoryTheory.congr_inv_app_of_whiskerLeft_eq` and
  `DCAG.CategoryTheory.map_congr_inv_app_of_whiskerRight_eq`: compatibility of a natural
  transformation with an equality of functors.
* `AlgebraicGeometry.Space.modulePullbackSplit_congr_left_natTrans` and
  `AlgebraicGeometry.Space.modulePullbackSplit_congr_right_natTrans`: compatibility of
  `modulePullbackSplit` with an equality of one of the two morphisms.
* `AlgebraicGeometry.Space.modulePasting_pentagon_bottom`,
  `AlgebraicGeometry.Space.modulePasting_pentagon_top`,
  `AlgebraicGeometry.Space.modulePasting_pentagon_middle`,
  `AlgebraicGeometry.Space.modulePasting_congr_rightSquare` and
  `AlgebraicGeometry.Space.modulePasting_congr_leftSquare`: the compatibilities around the two
  squares of a rectangle.
* `AlgebraicGeometry.Space.modulePasting_factors`: the horizontal pasting of the comparisons of the
  squares, each written as a composite of three factors.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open DCAG.Cohomology.DerivedBaseChangePasting (transportNatTrans transportNatTrans_app)

universe u

namespace DCAG.CategoryTheory

/-- Transporting a componentwise identity between inverse comparisons along `eqToIso`s. -/
private theorem eqToIso_trans_inv_app_comp {A B : Type*} [Category* A] [Category* B]
    {K₁ K₂ L₁ L₂ H₁ H₂ : A ⥤ B} (C₁ : K₁ ≅ H₁) (C₂ : K₂ ≅ H₂)
    (q : K₁ = K₂) (r₁ : L₁ = K₁) (r₂ : L₂ = K₂) (s : L₁ = L₂) (M : A)
    (x : H₁.obj M ⟶ H₂.obj M)
    (hM : x ≫ C₂.inv.app M = C₁.inv.app M ≫ (transportNatTrans q).app M) :
    x ≫ (eqToIso r₂ ≪≫ C₂).inv.app M =
      (eqToIso r₁ ≪≫ C₁).inv.app M ≫ (transportNatTrans s).app M := by
  simp only [Iso.trans_inv, eqToIso.inv, NatTrans.comp_app, eqToHom_app,
    transportNatTrans_app, Category.assoc] at hM ⊢
  rw [reassoc_of% hM]
  simp only [eqToHom_trans]

/-- A family of isomorphisms of functors that commutes with an equality of the outer functors, as an
equation of natural transformations, commutes with it on components. -/
theorem congr_inv_app_of_whiskerLeft_eq {A B C : Type*}
    [Category* A] [Category* B] [Category* C]
    {G : C ⥤ A} {F₁ F₂ : A ⥤ B} {K₁ K₂ L₁ L₂ : C ⥤ B}
    (C₁ : K₁ ≅ G ⋙ F₁) (C₂ : K₂ ≅ G ⋙ F₂) (D₁ : L₁ ≅ G ⋙ F₁) (D₂ : L₂ ≅ G ⋙ F₂)
    (p : F₁ = F₂) (q : K₁ = K₂) (r₁ : L₁ = K₁) (r₂ : L₂ = K₂) (s : L₁ = L₂)
    (h₁ : D₁ = eqToIso r₁ ≪≫ C₁) (h₂ : D₂ = eqToIso r₂ ≪≫ C₂)
    (h : Functor.whiskerLeft G (transportNatTrans p) ≫ C₂.inv =
      C₁.inv ≫ transportNatTrans q)
    (M : C) :
    (transportNatTrans p).app (G.obj M) ≫ D₂.inv.app M =
      D₁.inv.app M ≫ (transportNatTrans s).app M := by
  subst h₁ h₂
  exact eqToIso_trans_inv_app_comp C₁ C₂ q r₁ r₂ s M _
    (by simpa only [NatTrans.comp_app, Functor.whiskerLeft_app] using NatTrans.congr_app h M)

/-- A family of isomorphisms of functors that commutes with an equality of the inner functors, as an
equation of natural transformations, commutes with it on components. -/
theorem map_congr_inv_app_of_whiskerRight_eq {A B C : Type*}
    [Category* A] [Category* B] [Category* C]
    {G₁ G₂ : C ⥤ A} {F : A ⥤ B} {K₁ K₂ L₁ L₂ : C ⥤ B}
    (C₁ : K₁ ≅ G₁ ⋙ F) (C₂ : K₂ ≅ G₂ ⋙ F) (D₁ : L₁ ≅ G₁ ⋙ F) (D₂ : L₂ ≅ G₂ ⋙ F)
    (p : G₁ = G₂) (q : K₁ = K₂) (r₁ : L₁ = K₁) (r₂ : L₂ = K₂) (s : L₁ = L₂)
    (h₁ : D₁ = eqToIso r₁ ≪≫ C₁) (h₂ : D₂ = eqToIso r₂ ≪≫ C₂)
    (h : Functor.whiskerRight (transportNatTrans p) F ≫ C₂.inv =
      C₁.inv ≫ transportNatTrans q)
    (M : C) :
    F.map ((transportNatTrans p).app M) ≫ D₂.inv.app M =
      D₁.inv.app M ≫ (transportNatTrans s).app M := by
  subst h₁ h₂
  exact eqToIso_trans_inv_app_comp C₁ C₂ q r₁ r₂ s M _
    (by simpa only [NatTrans.comp_app, Functor.whiskerRight_app] using NatTrans.congr_app h M)

end DCAG.CategoryTheory

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The comparison for a composite and equalities of morphisms -/

section Named

variable {V W : AlgebraicSpaces B S hS}

/-- The equality of module inverse images induced by an equality of morphisms. -/
theorem modulePullbackEq {k₁ k₂ : V ⟶ W} (e : k₁ = k₂) :
    modulePullback B S hS k₁ = modulePullback B S hS k₂ :=
  congrArg (modulePullback B S hS) e

/-- The inverse images along two composites with equal inner morphisms are equal. -/
theorem modulePullbackCompEqLeft {X Y Z : AlgebraicSpaces B S hS} {a₁ a₂ : X ⟶ Y} (e : a₁ = a₂)
    (b : Y ⟶ Z) :
    modulePullback B S hS (a₁ ≫ b) = modulePullback B S hS (a₂ ≫ b) :=
  congrArg (fun k : X ⟶ Y ↦ modulePullback B S hS (k ≫ b)) e

/-- The inverse images along two composites with equal outer morphisms are equal. -/
theorem modulePullbackCompEqRight {X Y Z : AlgebraicSpaces B S hS} (a : X ⟶ Y) {b₁ b₂ : Y ⟶ Z}
    (e : b₁ = b₂) :
    modulePullback B S hS (a ≫ b₁) = modulePullback B S hS (a ≫ b₂) :=
  congrArg (fun k : Y ⟶ Z ↦ modulePullback B S hS (a ≫ k)) e

/-- The comparison `(f ≫ g)^* ≅ g^* ⋙ f^*` of inverse images of modules. -/
def modulePullbackSplit {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullback B S hS (f ≫ g) ≅
      modulePullback B S hS g ⋙ modulePullback B S hS f :=
  (modulePullbackCompIso B S hS f g).symm

/-- The comparison `AlgebraicGeometry.Space.modulePullbackTriangle` is an equality of inverse images
followed by `AlgebraicGeometry.Space.modulePullbackSplit`. -/
theorem modulePullbackTriangle_eq_split {X Y Z : AlgebraicSpaces B S hS} {f : X ⟶ Y}
    {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k) :
    modulePullbackTriangle B S hS hk =
      eqToIso (modulePullbackEq hk.symm) ≪≫ modulePullbackSplit f g := rfl

/-! ### Compatibility of the comparison with equalities of morphisms -/

section Compat

variable {V W Z : AlgebraicSpaces B S hS}

/-- `AlgebraicGeometry.Space.modulePullbackSplit` commutes with an equality of the inner
morphism. -/
theorem modulePullbackSplit_congr_left_natTrans {k₁ k₂ : V ⟶ W} (e : k₁ = k₂) (a : W ⟶ Z)
    (p : modulePullback B S hS k₁ = modulePullback B S hS k₂)
    (q : modulePullback B S hS (k₁ ≫ a) = modulePullback B S hS (k₂ ≫ a)) :
    Functor.whiskerLeft (modulePullback B S hS a) (transportNatTrans p) ≫
        (modulePullbackSplit k₂ a).inv =
      (modulePullbackSplit k₁ a).inv ≫ transportNatTrans q := by
  subst e
  ext M
  simp

/-- `AlgebraicGeometry.Space.modulePullbackSplit` commutes with an equality of the outer
morphism. -/
theorem modulePullbackSplit_congr_right_natTrans (a : V ⟶ W) {k₁ k₂ : W ⟶ Z} (e : k₁ = k₂)
    (p : modulePullback B S hS k₁ = modulePullback B S hS k₂)
    (q : modulePullback B S hS (a ≫ k₁) = modulePullback B S hS (a ≫ k₂)) :
    Functor.whiskerRight (transportNatTrans p) (modulePullback B S hS a) ≫
        (modulePullbackSplit a k₂).inv =
      (modulePullbackSplit a k₁).inv ≫ transportNatTrans q := by
  subst e
  ext M
  simp

end Compat

end Named

/-! ### Associativity of the comparison -/

section Hyp

variable {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} (f'' : X'' ⟶ Y'') (g : Y' ⟶ Y)
    (h : Y'' ⟶ Y')
variable (f : X ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (g'' : X'' ⟶ X')

/-- For `f''`, `h` and `g`, the comparisons `f''^*h^*g^* ≅ (f'' ≫ h ≫ g)^*` through `f'' ≫ h` and
through `h ≫ g` agree. -/
theorem modulePasting_pentagon_bottom (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (modulePullbackCompIso B S hS f'' h).hom.app ((modulePullback B S hS g).obj M) ≫
        (modulePullbackTriangle B S hS
          (f := f'' ≫ h) (g := g) (Category.assoc f'' h g)).symm.hom.app M =
      (modulePullback B S hS f'').map
          ((modulePullbackCompIso B S hS h g).hom.app M) ≫
        (modulePullbackCompIso B S hS f'' (h ≫ g)).hom.app M := by
  simpa only [modulePullbackTriangle_rfl, Iso.symm_inv, Iso.symm_hom] using
    (modulePullbackTriangle_inv_app_assoc B S hS (f := f'') (g := h) (p := g)
    (k := f'' ≫ h) (q := h ≫ g) (r := f'' ≫ h ≫ g) rfl rfl rfl (Category.assoc f'' h g) M).symm

/-- For `g''`, `g'` and `f`, the comparisons `g''^*g'^*f^* ≅ ((g'' ≫ g') ≫ f)^*` through `g'' ≫ g'`
and through `g' ≫ f` agree. -/
theorem modulePasting_pentagon_top (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (modulePullbackCompIso B S hS g'' g').hom.app ((modulePullback B S hS f).obj M) ≫
        (modulePullbackCompIso B S hS (g'' ≫ g') f).hom.app M =
      (modulePullback B S hS g'').map ((modulePullbackCompIso B S hS g' f).hom.app M) ≫
        (modulePullbackTriangle B S hS (f := g'') (g := g' ≫ f)
          (Category.assoc g'' g' f).symm).symm.hom.app M := by
  simpa only [modulePullbackTriangle_rfl, Iso.symm_inv, Iso.symm_hom] using
    (modulePullbackTriangle_inv_app_assoc B S hS (f := g'') (g := g') (p := f)
    (k := g'' ≫ g') (q := g' ≫ f) (r := (g'' ≫ g') ≫ f) rfl rfl
    (Category.assoc g'' g' f).symm rfl M).symm

/-- For `g''`, `f'` and `g`, the comparisons `g''^*f'^*g^* ≅ (g'' ≫ f' ≫ g)^*` through `g'' ≫ f'`
and through `f' ≫ g` agree. -/
theorem modulePasting_pentagon_middle (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (modulePullbackCompIso B S hS g'' f').hom.app ((modulePullback B S hS g).obj M) ≫
        (modulePullbackTriangle B S hS (f := g'' ≫ f') (g := g)
          (Category.assoc g'' f' g)).symm.hom.app M =
      (modulePullback B S hS g'').map ((modulePullbackCompIso B S hS f' g).hom.app M) ≫
        (modulePullbackTriangle B S hS (f := g'') (g := f' ≫ g)
          (k := g'' ≫ f' ≫ g) rfl).symm.hom.app M := by
  simpa only [modulePullbackTriangle_rfl, Iso.symm_inv, Iso.symm_hom] using
    (modulePullbackTriangle_inv_app_assoc B S hS (f := g'') (g := f') (p := g)
    (k := g'' ≫ f') (q := f' ≫ g) (r := g'' ≫ f' ≫ g) rfl rfl rfl
    (Category.assoc g'' f' g) M).symm

/-! ### Compatibility with the commutativity of the two squares -/

/-- The comparison of `g''^*` with the pullback along the two composites of the right-hand square
`g' ≫ f = f' ≫ g` is compatible with the equality of these. -/
theorem modulePasting_congr_rightSquare (comm : g' ≫ f = f' ≫ g)
    (esq : modulePullback B S hS (f' ≫ g) = modulePullback B S hS (g' ≫ f))
    (eWR : modulePullback B S hS (g'' ≫ f' ≫ g) =
      modulePullback B S hS ((g'' ≫ g') ≫ f))
    (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (modulePullback B S hS g'').map ((transportNatTrans esq).app M) ≫
        (modulePullbackTriangle B S hS (f := g'') (g := g' ≫ f)
          (Category.assoc g'' g' f).symm).symm.hom.app M =
      (modulePullbackTriangle B S hS (f := g'') (g := f' ≫ g)
          (k := g'' ≫ f' ≫ g) rfl).symm.hom.app M ≫
        (transportNatTrans eWR).app M :=
  DCAG.CategoryTheory.map_congr_inv_app_of_whiskerRight_eq
    (modulePullbackSplit g'' (f' ≫ g)) (modulePullbackSplit g'' (g' ≫ f))
    (modulePullbackTriangle B S hS (f := g'') (g := f' ≫ g) (k := g'' ≫ f' ≫ g) rfl)
    (modulePullbackTriangle B S hS (f := g'') (g := g' ≫ f)
      (Category.assoc g'' g' f).symm)
    esq (modulePullbackCompEqRight g'' comm.symm) _ _ eWR
    (modulePullbackTriangle_eq_split rfl)
    (modulePullbackTriangle_eq_split (Category.assoc g'' g' f).symm)
    (modulePullbackSplit_congr_right_natTrans g'' comm.symm esq
      (modulePullbackCompEqRight g'' comm.symm))
    M

/-- The comparison of the pullback along the two composites of the left-hand square
`g'' ≫ f' = f'' ≫ h` with `g^*` is compatible with the equality of these. -/
theorem modulePasting_congr_leftSquare (comm' : g'' ≫ f' = f'' ≫ h)
    (esq' : modulePullback B S hS (f'' ≫ h) = modulePullback B S hS (g'' ≫ f'))
    (eRW : modulePullback B S hS (f'' ≫ h ≫ g) =
      modulePullback B S hS (g'' ≫ f' ≫ g))
    (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (transportNatTrans esq').app ((modulePullback B S hS g).obj M) ≫
        (modulePullbackTriangle B S hS (f := g'' ≫ f') (g := g)
          (Category.assoc g'' f' g)).symm.hom.app M =
      (modulePullbackTriangle B S hS (f := f'' ≫ h) (g := g)
          (Category.assoc f'' h g)).symm.hom.app M ≫
        (transportNatTrans eRW).app M :=
  DCAG.CategoryTheory.congr_inv_app_of_whiskerLeft_eq
    (modulePullbackSplit (f'' ≫ h) g) (modulePullbackSplit (g'' ≫ f') g)
    (modulePullbackTriangle B S hS (f := f'' ≫ h) (g := g) (Category.assoc f'' h g))
    (modulePullbackTriangle B S hS (f := g'' ≫ f') (g := g) (Category.assoc g'' f' g))
    esq' (modulePullbackCompEqLeft comm'.symm g) _ _ eRW
    (modulePullbackTriangle_eq_split (Category.assoc f'' h g))
    (modulePullbackTriangle_eq_split (Category.assoc g'' f' g))
    (modulePullbackSplit_congr_left_natTrans comm'.symm g esq'
      (modulePullbackCompEqLeft comm'.symm g))
    M

end Hyp

/-! ### The pasting -/

section Pasting

variable {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (f'' : X'' ⟶ Y'') (g : Y' ⟶ Y) (g' : X' ⟶ X) (h : Y'' ⟶ Y') (g'' : X'' ⟶ X')

/-- The comparison of the inverse images around a rectangle is the horizontal pasting of those of
its two squares, each being the composite of `modulePullbackSplit`, an equality of inverse images
and the inverse of `modulePullbackSplit`. -/
theorem modulePasting_factors (comm : g' ≫ f = f' ≫ g) (comm' : g'' ≫ f' = f'' ≫ h)
    (hW : g'' ≫ f' ≫ g = (g'' ≫ g') ≫ f) (hR : f'' ≫ h ≫ g = g'' ≫ f' ≫ g)
    (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (modulePullback B S hS f'').map ((modulePullbackCompIso B S hS h g).inv.app M) ≫
        ((modulePullbackCompIso B S hS f'' h).hom.app ((modulePullback B S hS g).obj M) ≫
          (transportNatTrans
              (congrArg (fun k : X'' ⟶ Y' ↦ modulePullback B S hS k) comm').symm).app
            ((modulePullback B S hS g).obj M) ≫
          (modulePullbackCompIso B S hS g'' f').inv.app
            ((modulePullback B S hS g).obj M)) ≫
        (modulePullback B S hS g'').map
          ((modulePullbackCompIso B S hS f' g).hom.app M ≫
            (transportNatTrans
              (congrArg (fun k : X' ⟶ Y ↦ modulePullback B S hS k) comm).symm).app M ≫
            (modulePullbackCompIso B S hS g' f).inv.app M) ≫
        (modulePullbackCompIso B S hS g'' g').hom.app ((modulePullback B S hS f).obj M) =
      (modulePullbackCompIso B S hS f'' (h ≫ g)).hom.app M ≫
        (transportNatTrans (congrArg (fun k : X'' ⟶ Y ↦ modulePullback B S hS k)
          (pasteBaseComm f g f' g' h f'' g'' comm comm')).symm).app M ≫
        (modulePullbackCompIso B S hS (g'' ≫ g') f).inv.app M :=
  DCAG.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal
    (modulePullbackCompIso B S hS h g) (modulePullbackCompIso B S hS g'' g')
    (modulePullbackCompIso B S hS f' g) (modulePullbackCompIso B S hS g' f)
    (modulePullbackCompIso B S hS f'' h) (modulePullbackCompIso B S hS g'' f')
    (modulePullbackCompIso B S hS f'' (h ≫ g))
    (modulePullbackCompIso B S hS (g'' ≫ g') f)
    (modulePullbackTriangle B S hS (f := f'' ≫ h) (g := g) (Category.assoc f'' h g)).symm
    (modulePullbackTriangle B S hS (f := g'') (g := g' ≫ f)
      (Category.assoc g'' g' f).symm).symm
    (modulePullbackTriangle B S hS (f := g'') (g := f' ≫ g) (k := g'' ≫ f' ≫ g) rfl).symm
    (modulePullbackTriangle B S hS (f := g'' ≫ f') (g := g) (Category.assoc g'' f' g)).symm
    (congrArg (fun k : X' ⟶ Y ↦ modulePullback B S hS k) comm).symm
    (congrArg (fun k : X'' ⟶ Y' ↦ modulePullback B S hS k) comm').symm
    (congrArg (fun k : X'' ⟶ Y ↦ modulePullback B S hS k)
      (pasteBaseComm f g f' g' h f'' g'' comm comm')).symm
    (modulePullbackEq hW) (modulePullbackEq hR)
    (modulePasting_pentagon_bottom f'' g h) (modulePasting_pentagon_top f g' g'')
    (modulePasting_pentagon_middle g f' g'')
    (modulePasting_congr_rightSquare g f f' g' g'' comm
      (congrArg (fun k : X' ⟶ Y ↦ modulePullback B S hS k) comm).symm
      (modulePullbackEq hW))
    (modulePasting_congr_leftSquare f'' g h f' g'' comm'
      (congrArg (fun k : X'' ⟶ Y' ↦ modulePullback B S hS k) comm').symm
      (modulePullbackEq hR))
    M

end Pasting

end AlgebraicGeometry.Space
