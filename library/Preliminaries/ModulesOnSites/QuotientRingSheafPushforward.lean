/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/QuotientRingSheafPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.QuotientRingSheafRecognition

/-!
# The pushforward of a quotient of a sheaf of rings

Let `G` be a continuous and cocontinuous functor of sites, `O` a sheaf of commutative rings on the
target and `I` a sheaf of ideals of `O`. Then `G_* (O/I)` is the quotient of `G_* O` by the
pushforward of `I`.

## Main definitions

* `DCAG.Sites.pushforwardQuotientRingIso`: this isomorphism.

## Main results

* `DCAG.Sites.ker_toQuotientRingSheaf_app`: the kernel of `O(V) ⟶ (O/I)(V)` is `I(V)`.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
* [Stacks Project, Tag 00XA](https://stacks.math.columbia.edu/tag/00XA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Sites

section Objectwise

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {O : Sheaf J CommRingCat.{u}} [HasWeakSheafify J CommRingCat.{u}]

/-- The kernel of `O(V) ⟶ (O/I)(V)` is `I(V)`. -/
theorem ker_toQuotientRingSheaf_app (I : IdealSubsheaf O) (V : Cᵒᵖ) :
    RingHom.ker ((toQuotientRingSheaf I).hom.app V).hom = sectionIdeal I V :=
  SetLike.ext fun a =>
    Iff.trans (SheafOfModules.mem_kerIdeal (quotientRingHom I) V a).symm
      (SetLike.ext_iff.1 (congrArg (fun N : IdealSubsheaf O => N.obj V)
        (kerIdeal_quotientRingHom I)) a)

end Objectwise

section Pushforward

variable {Cs : Type u} [Category.{u} Cs] {Ct : Type u} [Category.{u} Ct]
  (Js : GrothendieckTopology Cs) {Jt : GrothendieckTopology Ct} (G : Cs ⥤ Ct)
  [G.IsContinuous Js Jt] [G.IsCocontinuous Js Jt]
  [Js.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Jt.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify Js CommRingCat.{u}] [HasWeakSheafify Jt CommRingCat.{u}]
  {O : Sheaf Jt CommRingCat.{u}} (I : IdealSubsheaf O)

/-- The pushforward of sheaves of commutative rings along `G`. -/
abbrev commRingPushforward : Sheaf Jt CommRingCat.{u} ⥤ Sheaf Js CommRingCat.{u} :=
  G.sheafPushforwardContinuous CommRingCat.{u} Js Jt

/-- The pushforward `G_* O ⟶ G_* (O/I)` of the quotient map. -/
abbrev pushforwardToQuotientRingSheaf :
    (commRingPushforward Js G).obj O ⟶ (commRingPushforward Js G).obj (quotientRingSheaf I) :=
  (commRingPushforward Js G).map (toQuotientRingSheaf I)

/-- The pushforward of the quotient map is locally surjective. -/
instance isLocallySurjective_pushforwardToQuotientRingSheaf :
    Presheaf.IsLocallySurjective Js (pushforwardToQuotientRingSheaf Js G I).hom :=
  haveI := isLocallySurjective_toQuotientRingSheaf I
  Presheaf.isLocallySurjective_whisker Js Jt G (toQuotientRingSheaf I).hom

omit [G.IsCocontinuous Js Jt] [Js.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [HasWeakSheafify Js CommRingCat] in
/-- The kernel of the pushforward of the quotient map over `V` is `I(G(V))`. -/
theorem ker_pushforwardToQuotientRingSheaf_app (V : Csᵒᵖ) :
    RingHom.ker ((pushforwardToQuotientRingSheaf Js G I).hom.app V).hom =
      sectionIdeal I (op (G.obj V.unop)) :=
  ker_toQuotientRingSheaf_app I (op (G.obj V.unop))

/-- If `I'` is a sheaf of ideals of `G_* O` with the sections `I(G(V))`, then `G_* O / I' ≅ G_*
(O/I)`. -/
def pushforwardQuotientRingIso (I' : IdealSubsheaf ((commRingPushforward Js G).obj O))
    (hI' : ∀ V : Csᵒᵖ, sectionIdeal I' V = sectionIdeal I (op (G.obj V.unop))) :
    quotientRingSheaf I' ≅ (commRingPushforward Js G).obj (quotientRingSheaf I) :=
  quotientRingSheafIso (pushforwardToQuotientRingSheaf Js G I) I' fun V =>
    (ker_pushforwardToQuotientRingSheaf_app Js G I V).trans (hI' V).symm

end Pushforward

end DCAG.Sites

end
