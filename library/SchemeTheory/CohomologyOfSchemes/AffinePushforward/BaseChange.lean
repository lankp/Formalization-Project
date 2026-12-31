/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffinePushforward/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The base change morphism for direct images of modules

For a commutative square `g' ≫ f = f' ≫ g` of schemes:

* `DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso`: `f_* g'_* ≅ g_* f'_*`.
* `DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans`: the base change morphism `g^* f_* ⟶
  f'_* g'^*`.
* `DCAG.AlgebraicGeometry.AffinePushforward.pullbackRestrictIso`: the restriction of an inverse
  image to an open is the inverse image along the restricted morphism.

## References

* [Stacks Project, Tag 02KF](https://stacks.math.columbia.edu/tag/02KF)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffinePushforward

section BaseChange

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The isomorphism `f_* g'_* ≅ g_* f'_*` for a commutative square `g' ≫ f = f' ≫ g`. -/
noncomputable def pushforwardSquareIso (w : g' ≫ f = f' ≫ g) :
    Scheme.Modules.pushforward g' ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward f' ⋙ Scheme.Modules.pushforward g :=
  Scheme.Modules.pushforwardComp g' f ≪≫ Scheme.Modules.pushforwardCongr w ≪≫
    (Scheme.Modules.pushforwardComp f' g).symm

/-- The base change morphism `g^* f_* ⟶ f'_* g'^*` for a commutative square `g' ≫ f = f' ≫ g` of
schemes. -/
noncomputable def baseChangeNatTrans (w : g' ≫ f = f' ≫ g) :
    Scheme.Modules.pushforward f ⋙ Scheme.Modules.pullback g ⟶
      Scheme.Modules.pullback g' ⋙ Scheme.Modules.pushforward f' :=
  (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g')
      (Scheme.Modules.pullbackPushforwardAdjunction g)).symm
    ((Scheme.Modules.pushforwardComp g' f).hom ≫
      (Scheme.Modules.pushforwardCongr w).hom ≫
      (Scheme.Modules.pushforwardComp f' g).inv)

/-- The base change morphism is the mate of `pushforwardSquareIso` under the adjunctions of inverse
and direct images. -/
lemma baseChangeNatTrans_eq (w : g' ≫ f = f' ≫ g) :
    baseChangeNatTrans w =
      (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g')
        (Scheme.Modules.pullbackPushforwardAdjunction g)).symm (pushforwardSquareIso w).hom :=
  rfl

end BaseChange

/-! ### Restriction of an inverse image to an open of the source -/

section PullbackRestrict

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-- The functor `pullback f ⋙ restrictFunctor (f ⁻¹ᵁ V).ι` is left adjoint to the direct image along
`(f ⁻¹ᵁ V).ι ≫ f`. -/
noncomputable def pullbackRestrictAdjunction :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι ⊣
      Scheme.Modules.pushforward ((f ⁻¹ᵁ V).ι ≫ f) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι)).ofNatIsoRight
    (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ V).ι f)

/-- The functor `restrictFunctor V.ι ⋙ pullback (f ∣_ V)` is left adjoint to the direct image along
`(f ∣_ V) ≫ V.ι`. -/
noncomputable def restrictPullbackAdjunction :
    Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.pullback (f ∣_ V) ⊣
      Scheme.Modules.pushforward ((f ∣_ V) ≫ V.ι) :=
  ((Scheme.Modules.restrictAdjunction V.ι).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ V))).ofNatIsoRight
    (Scheme.Modules.pushforwardComp (f ∣_ V) V.ι)

/-- The restriction of `f^* M` to `f ⁻¹ᵁ V` is the inverse image along `f ∣_ V` of the restriction
of `M` to `V`. -/
noncomputable def pullbackRestrictIso :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι ≅
      Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.pullback (f ∣_ V) :=
  (pullbackRestrictAdjunction f V).leftAdjointUniq
    ((restrictPullbackAdjunction f V).ofNatIsoRight
      (Scheme.Modules.pushforwardCongr (morphismRestrict_ι f V)))

end PullbackRestrict

end DCAG.AlgebraicGeometry.AffinePushforward

end
