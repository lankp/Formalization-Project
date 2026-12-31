/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FlatBaseChangeComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Pasting
public import SchemeTheory.Descent.FlatBaseChange

/-!
# The base-change morphism in terms of inverse images

For a commutative square of schemes
```
X' --g'--> X
|f'        |f
S' --g-->  S
```
the base-change morphism `g^* f_* ⟶ f'_* g'^*` is defined from the isomorphism of the two composite
direct images. It is also the mate of the isomorphism of the two composite inverse images.

## Main results

* `DCAG.Modules.conjugateEquiv_pullbackSquareIso_hom`: the isomorphism of the direct images is
  conjugate to that of the inverse images.
* `DCAG.Modules.baseChangeNatTrans_eq_mateEquiv`: the base-change morphism is the mate of the
  isomorphism of the inverse images.
* `DCAG.Modules.baseChangeNatTrans_app` and `DCAG.Modules.homEquiv_pullbackSquareIso_comp`: the
  base-change morphism is the transpose of `f'^* g^* f_* M ≅ g'^* f^* f_* M ⟶ g'^* M`.

## References

* [Stacks Project, Tag 02KF](https://stacks.math.columbia.edu/tag/02KF)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Modules

variable {X Y Z : Scheme.{u}}

/-- The comparison of the pullbacks along equal morphisms is the identity if the morphisms are
the same. -/
lemma pullbackCongr_rfl (a : X ⟶ Y) :
    Scheme.Modules.pullbackCongr (rfl : a = a) = Iso.refl _ := rfl

/-- The comparison of the pushforwards along equal morphisms is the identity if the morphisms are
the same. -/
lemma pushforwardCongr_rfl (a : X ⟶ Y) :
    Scheme.Modules.pushforwardCongr (rfl : a = a) = Iso.refl _ := by
  ext M U; simp

/-- The comparison of the pushforwards along equal morphisms is conjugate to that of the
pullbacks. -/
lemma conjugateEquiv_pullbackCongr_hom {a b : X ⟶ Y} (h : a = b) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction a)
        (Scheme.Modules.pullbackPushforwardAdjunction b)
        (Scheme.Modules.pullbackCongr h.symm).hom =
      (Scheme.Modules.pushforwardCongr h).hom := by
  subst h
  rw [pullbackCongr_rfl, pushforwardCongr_rfl]
  simp

section Bridge

variable {X' S' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ Y} {g : S' ⟶ Y}

/-- The isomorphism of the two composite direct images in a commutative square is conjugate to
that of the two composite inverse images. -/
lemma conjugateEquiv_pullbackSquareIso_hom (w : g' ≫ f = f' ≫ g) :
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
          (Scheme.Modules.pullbackPushforwardAdjunction g'))
        ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
          (Scheme.Modules.pullbackPushforwardAdjunction f'))
        (pullbackTwoSquare f f' g g' w) =
      (DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso w).hom := by
  rw [DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso]
  change conjugateEquiv _ _
      ((Scheme.Modules.pullbackComp f' g).hom ≫
        (Scheme.Modules.pullbackCongr w.symm).hom ≫
        (Scheme.Modules.pullbackComp g' f).inv) = _
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Scheme.Modules.conjugateEquiv_pullbackComp_inv g' f,
      ← conjugateEquiv_pullbackCongr_hom w,
      ← DCAG.ModuleSkyscraper.conjugateEquiv_pullbackComp_hom f' g,
      conjugateEquiv_comp, conjugateEquiv_comp, Category.assoc]

/-- The base-change morphism is the mate of the isomorphism of the two composite inverse images. -/
theorem baseChangeNatTrans_eq_mateEquiv (w : g' ≫ f = f' ≫ g) :
    DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans w =
      (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
        (Scheme.Modules.pullbackPushforwardAdjunction f')
        (pullbackTwoSquare f f' g g' w)) := by
  have key := iterated_mateEquiv_conjugateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction f')
      (Scheme.Modules.pullbackPushforwardAdjunction g)
      (Scheme.Modules.pullbackPushforwardAdjunction g')
      (pullbackTwoSquare f f' g g' w)
  rw [conjugateEquiv_pullbackSquareIso_hom w] at key
  rw [DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans_eq, ← key]
  exact (mateEquiv _ _).symm_apply_apply _

/-- The base-change morphism is the composite of the unit of `f'^* ⊣ f'_*` with the direct image
of `f'^* g^* f_* M ≅ g'^* f^* f_* M ⟶ g'^* M`. -/
theorem baseChangeNatTrans_app (w : g' ≫ f = f' ≫ g) (M : X.Modules) :
    (DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans w).app M =
      (Scheme.Modules.pullbackPushforwardAdjunction f').unit.app
          ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj M)) ≫
        (Scheme.Modules.pushforward f').map
          ((pullbackSquareIso f f' g g' w).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
            (Scheme.Modules.pullback g').map
              ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app M)) := by
  rw [baseChangeNatTrans_eq_mateEquiv]
  simp [pullbackTwoSquare, Functor.map_comp]

/-- The base-change morphism is the transpose of `f'^* g^* f_* M ≅ g'^* f^* f_* M ⟶ g'^* M` under
`f'^* ⊣ f'_*`. -/
theorem homEquiv_pullbackSquareIso_comp (w : g' ≫ f = f' ≫ g) (M : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f').homEquiv
        ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj M))
        ((Scheme.Modules.pullback g').obj M)
        ((pullbackSquareIso f f' g g' w).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
          (Scheme.Modules.pullback g').map
            ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app M)) =
      (DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans w).app M := by
  rw [baseChangeNatTrans_app, Adjunction.homEquiv_unit]

end Bridge

end DCAG.Modules

end
