/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SlicePost/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Direct images and slice sites

Let `u : C ⥤ D` be a continuous functor of sites and `V` an object of `C`. Write `f_*` and `f'_*`
for the restriction of sheaves along `u` and along `C/V ⥤ D/u(V)`, `f⁻¹` and `f'⁻¹` for their left
adjoints, and `j_!` and `j⁻¹` for the extension from and the restriction to a slice.

## Main definitions

* `CategoryTheory.sheafPullbackOverPostIso`: the isomorphism `j_! f'⁻¹ ≅ f⁻¹ j_!`.

## Main results

* `CategoryTheory.sheafPushforwardContinuous_overPost_eq`: `f'_* j⁻¹ = j⁻¹ f_*`.

## References

* [Stacks Project, Tag 03CF](https://stacks.math.columbia.edu/tag/03CF)
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory

universe v u v' u'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (u : C ⥤ D) [u.IsContinuous J K] (V : C)
  [(Over.post (X := V) u).IsContinuous (J.over V) (K.over (u.obj V))] (A : Type*) [Category A]

/-- For a sheaf on `D`, restriction to `D/u(V)` followed by the direct image to `C/V` is the
direct image to `C` followed by restriction to `C/V`: `f'_* j⁻¹ = j⁻¹ f_*`. -/
@[stacks 03CF "(d)"]
theorem sheafPushforwardContinuous_overPost_eq :
    (Over.forget (u.obj V)).sheafPushforwardContinuous A (K.over (u.obj V)) K ⋙
        (Over.post (X := V) u).sheafPushforwardContinuous A (J.over V) (K.over (u.obj V)) =
      u.sheafPushforwardContinuous A J K ⋙
        (Over.forget V).sheafPushforwardContinuous A (J.over V) J :=
  rfl

variable [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [((Over.forget V).sheafPushforwardContinuous A (J.over V) J).IsRightAdjoint]
  [((Over.forget (u.obj V)).sheafPushforwardContinuous A (K.over (u.obj V)) K).IsRightAdjoint]
  [((Over.post (X := V) u).sheafPushforwardContinuous A (J.over V)
        (K.over (u.obj V))).IsRightAdjoint]

/-- The isomorphism `j_! f'⁻¹ ≅ f⁻¹ j_!` of functors from sheaves on `C/V` to sheaves on `D`. -/
@[stacks 03CF "an isomorphism of the proof"]
noncomputable def sheafPullbackOverPostIso :
    (Over.post (X := V) u).sheafPullback A (J.over V) (K.over (u.obj V)) ⋙
        (Over.forget (u.obj V)).sheafPullback A (K.over (u.obj V)) K ≅
      (Over.forget V).sheafPullback A (J.over V) J ⋙ u.sheafPullback A J K :=
  letI adjPost := (Over.post (X := V) u).sheafAdjunctionContinuous A (J.over V) (K.over (u.obj V))
  letI adjForgetU := (Over.forget (u.obj V)).sheafAdjunctionContinuous A (K.over (u.obj V)) K
  letI adjForgetV := (Over.forget V).sheafAdjunctionContinuous A (J.over V) J
  letI adjU := u.sheafAdjunctionContinuous A J K
  Adjunction.leftAdjointUniq (adjPost.comp adjForgetU)
    ((sheafPushforwardContinuous_overPost_eq J K u V A).symm ▸ adjForgetV.comp adjU)

end CategoryTheory
