/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/Relocalize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable

/-!
# Relocalization, computed in the slices `Sh(C)/h_U^#`

Let `(C, J)` be a site and let `f : V ⟶ U` be a morphism of `C`.  Stacks 03EH attaches to `f` the
relocalization functor `j = Over.map f : C/V ⥤ C/U`, continuous and cocontinuous, with
`j_{V!} = j_{U!} ∘ j_!`.  Stacks 04IL computes the two functors `j_!` and `j^{-1}` *after* the
identifications `Sh(C/V) = Sh(C)/h_V^#` and `Sh(C/U) = Sh(C)/h_U^#` of Stacks 00Y1: they become

1. `j^{-1}(H --φ--> h_U^#) = (H ×_{φ, h_U^#, h_f^#} h_V^# ⟶ h_V^#)`, base change along `h_f^#`;
2. `j_!(H --φ--> h_V^#) = (H --φ ≫ h_f^#--> h_U^#)`, postcomposition with `h_f^#`.

Here `h_f^#` is `(presheafToSheaf J (Type v)).map (yoneda.map f) : h_V^# ⟶ h_U^#`.

**Which direction of the identification is used.**  Throughout, the identification of Stacks 00Y1
is used in its forward direction, as the functor
`Φ_U := CategoryTheory.OverShriek.sheafFunctorToOver J : Sh(C/U) ⥤ Sh(C)/h_U^#` — the sheaf level
`j_{U!}` viewed as a functor into the slice.  Both statements are isomorphisms of composites in
which `Φ_U` and `Φ_V` appear on one side only, so neither depends on a choice of inverse for the
equivalence: (2) is `j_! ⋙ Φ_U ≅ Φ_V ⋙ Over.map h_f^#` and (1) is
`j^{-1} ⋙ Φ_V ≅ Φ_U ⋙ Over.pullback h_f^#`.

## The proof

Stacks proves (2) first and then deduces (1) "by using that `j^{-1}` is the right adjoint to `j_!`
and that the rule in (1) is the right adjoint to the rule in (2)"; that is exactly the structure
here, `inverseImageCompSheafFunctorToOverIso` being obtained from
`shriekCompSheafFunctorToOverIso` by uniqueness of right adjoints.

Statement (2) is proved at the level of *presheaves*, where the two structural maps to `h_U`
literally agree, and then transported through sheafification.  The presheaf level relocalization
functor is

```
  Λ G = (W --a--> U) ↦ { (ψ, s) | ψ : W ⟶ V, s ∈ G(W --ψ--> V), ψ ≫ f = a } ,
```

which is `presheafFunctorToOver ⋙ Over.map (yoneda.map f) ⋙ fiberFunctor (𝟙 (yoneda.obj U))`:
composing the presheaf level statement (2) with the presheaf level equivalence of Stacks 00Y1
makes it hold *by construction*, and the only thing left to prove about `Λ` is that it is the
presheaf level `j_!`, i.e. that it is left adjoint to restriction along `Over.map f`
(`relocalizeAdjunction`).  Sheafifying that adjunction identifies `Λ` with the sheaf level `j_!`
(`relocalizeSheafifyIso`), and the passage from `Λ` to the slice `Sh(C)/h_U^#` uses that
`Φ_U` does not see the difference between a presheaf and its sheafification
(`sheafifyCompFunctorToOverIso`), which holds because `j_{U!}` inverts `presheafToSheaf` of the
sheafification map and Stacks 03CD identifies `j_{U!}(-^#)` with `(∐-presheaf)^#`.

## Main results

* `CategoryTheory.OverShriek.relocalizePresheafFunctor`: the presheaf level `j_!`, `Λ` above.
* `CategoryTheory.OverShriek.relocalizeAdjunction`: `Λ` is left adjoint to restriction along
  `Over.map f`, i.e. `Λ` is the presheaf level `j_!`.

Tags covered: 04IL.
-/

@[expose] public section

open CategoryTheory Opposite

universe v v' u u'

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U)

/-! ### The presheaf level relocalization functor and its adjunction -/

/-- **The presheaf level `j_!` for `j = Over.map f`.**  It sends a presheaf `G` on `C/V` to

```
  (W --a--> U) ↦ { (ψ, s) | ψ : W ⟶ V, s ∈ G(W --ψ--> V), ψ ≫ f = a } ,
```

the part of the coproduct presheaf `∐_{ψ : W ⟶ V} G(W --ψ--> V)` of Stacks 03CD lying over `a`.
Presenting it as `presheafFunctorToOver ⋙ Over.map (yoneda.map f) ⋙ fiberFunctor 𝟙` — push `G` to
the coproduct presheaf over `h_V`, view it over `h_U` along `h_f`, and take fibres — is what makes
`relocalizePresheafFunctorToOverIso` hold by construction. -/
def relocalizePresheafFunctor : ((Over V)ᵒᵖ ⥤ Type v) ⥤ ((Over U)ᵒᵖ ⥤ Type v) :=
  presheafFunctorToOver ⋙ Over.map (yoneda.map f) ⋙ fiberFunctor (𝟙 (yoneda.obj U))

/-- Restriction of presheaves along `j = Over.map f`, i.e. the presheaf level `j^{-1}`. -/
abbrev relocalizeRestrict : ((Over U)ᵒᵖ ⥤ Type v) ⥤ ((Over V)ᵒᵖ ⥤ Type v) :=
  (Functor.whiskeringLeft (Over V)ᵒᵖ (Over U)ᵒᵖ (Type v)).obj (Over.map f).op

variable {G : (Over V)ᵒᵖ ⥤ Type v} {F : (Over U)ᵒᵖ ⥤ Type v}

/-- A map `Λ G ⟶ F` restricts to a map `G ⟶ j^{-1}F`: a section `s` of `G` over `(W, ψ)` is the
section `(ψ, s)` of `Λ G` over `(W, ψ ≫ f)`. -/
def relocalizeToRestricted (α : (relocalizePresheafFunctor f).obj G ⟶ F) :
    G ⟶ (relocalizeRestrict f).obj F where
  app W := ↾fun s => α.app (op (Over.mk (W.unop.hom ≫ f))) ⟨⟨W.unop.hom, s⟩, rfl⟩
  naturality W W' g := by
    ext s
    have key : (((relocalizePresheafFunctor f).obj G).map ((Over.map f).op.map g))
        (⟨⟨W.unop.hom, s⟩, rfl⟩ :
          ((relocalizePresheafFunctor f).obj G).obj (op (Over.mk (W.unop.hom ≫ f))))
          = ⟨⟨W'.unop.hom, G.map g s⟩, rfl⟩ :=
      Subtype.ext (sigmaMk_eq G s _ g.unop rfl)
    exact (congrArg (fun t => α.app (op (Over.mk (W'.unop.hom ≫ f))) t) key).symm.trans
      (NatTrans.naturality_apply α ((Over.map f).op.map g)
        (⟨⟨W.unop.hom, s⟩, rfl⟩ :
          ((relocalizePresheafFunctor f).obj G).obj (op (Over.mk (W.unop.hom ≫ f)))))

/-- Given `β : G ⟶ j^{-1}F`, a factorization `ψ ≫ f = W.hom` and a section `s` of `G` over
`(W.left, ψ)`, the section of `F` over `W` obtained by restricting `β(s)` along the identity of
`W.left`, viewed as a morphism `W ⟶ (W.left, ψ ≫ f)` of `C/U`. -/
def relocalizeDescend (β : G ⟶ (relocalizeRestrict f).obj F) {W : Over U} {ψ : W.left ⟶ V}
    (h : ψ ≫ f = W.hom) (s : G.obj (op (Over.mk ψ))) : F.obj (op W) :=
  F.map (Over.homMk (𝟙 W.left) (by rw [Category.id_comp]; exact h) :
      W ⟶ Over.mk (ψ ≫ f)).op (β.app (op (Over.mk ψ)) s)

/-- `relocalizeDescend` is compatible with restriction along a morphism `m` of `C/U`, the
factorization being transported by composing `ψ` with `m.left`.  This is the naturality of
`relocalizeOfRestricted`, and it comes from the naturality of `β`. -/
lemma relocalizeDescend_map (β : G ⟶ (relocalizeRestrict f).obj F) {W W' : Over U} (m : W' ⟶ W)
    {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) (s : G.obj (op (Over.mk ψ))) :
    F.map m.op (relocalizeDescend f β h s) =
      relocalizeDescend f β (W := W') (ψ := m.left ≫ ψ)
        (by rw [Category.assoc, h]; exact Over.w m)
        (G.map (Over.homMk m.left rfl : Over.mk (m.left ≫ ψ) ⟶ Over.mk ψ).op s) := by
  have hβ : β.app (op (Over.mk (m.left ≫ ψ)))
        (G.map (Over.homMk m.left rfl : Over.mk (m.left ≫ ψ) ⟶ Over.mk ψ).op s)
      = F.map ((Over.map f).map
          (Over.homMk m.left rfl : Over.mk (m.left ≫ ψ) ⟶ Over.mk ψ)).op
        (β.app (op (Over.mk ψ)) s) :=
    NatTrans.naturality_apply β
      (Over.homMk m.left rfl : Over.mk (m.left ≫ ψ) ⟶ Over.mk ψ).op s
  unfold relocalizeDescend
  rw [hβ, ← F.map_comp_apply, ← F.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun n : W' ⟶ Over.mk (ψ ≫ f) => F.map n.op (β.app (op (Over.mk ψ)) s))
    (Over.OverMorphism.ext (by simp))

/-- A map `G ⟶ j^{-1}F` extends to a map `Λ G ⟶ F`. -/
def relocalizeOfRestricted (β : G ⟶ (relocalizeRestrict f).obj F) :
    (relocalizePresheafFunctor f).obj G ⟶ F where
  app W := ↾fun p => relocalizeDescend f β (W := W.unop) (ψ := p.val.fst) p.2 p.val.snd
  naturality W W' g := by
    ext ⟨⟨ψ, s⟩, hψ⟩
    exact (relocalizeDescend_map f β g.unop (ψ := ψ) hψ s).symm

/-- When the factorization is the tautological one, `relocalizeDescend` restricts along an identity
and therefore does nothing. -/
lemma relocalizeDescend_self (β : G ⟶ (relocalizeRestrict f).obj F) {X : C} (ψ : X ⟶ V)
    (s : G.obj (op (Over.mk ψ))) :
    relocalizeDescend f β (W := Over.mk (ψ ≫ f)) (ψ := ψ) rfl s = β.app (op (Over.mk ψ)) s := by
  unfold relocalizeDescend
  have hid : (Over.homMk (𝟙 (Over.mk (ψ ≫ f)).left)
      (by rw [Category.id_comp]) : Over.mk (ψ ≫ f) ⟶ Over.mk (ψ ≫ f)) = 𝟙 _ :=
    Over.OverMorphism.ext (by simp)
  rw [hid]
  simp

/-- Restricting the extension of `β : G ⟶ j^{-1}F` recovers `β`: on the tautological
factorization `relocalizeDescend` restricts along an identity. -/
lemma relocalizeToRestricted_relocalizeOfRestricted (β : G ⟶ (relocalizeRestrict f).obj F) :
    relocalizeToRestricted f (relocalizeOfRestricted f β) = β := by
  ext W s
  exact relocalizeDescend_self f β W.unop.hom s

/-- Extending the restriction of `α : Λ G ⟶ F` recovers `α`: a section `(ψ, s)` of `Λ G` over
`W` is the restriction along `W ⟶ (W.left, ψ ≫ f)` of the tautological section `(ψ, s)`. -/
lemma relocalizeOfRestricted_relocalizeToRestricted
    (α : (relocalizePresheafFunctor f).obj G ⟶ F) :
    relocalizeOfRestricted f (relocalizeToRestricted f α) = α := by
  ext W ⟨⟨ψ, s⟩, hψ⟩
  have key : ((((relocalizePresheafFunctor f).obj G).map
        (Over.homMk (𝟙 W.unop.left) (by rw [Category.id_comp]; exact hψ) :
          W.unop ⟶ Over.mk (ψ ≫ f)).op)
      (⟨⟨ψ, s⟩, rfl⟩ :
        ((relocalizePresheafFunctor f).obj G).obj (op (Over.mk (ψ ≫ f))))) = ⟨⟨ψ, s⟩, hψ⟩ :=
    Subtype.ext (sigmaMk_eq_self G s _ (by simp))
  exact ((NatTrans.naturality_apply α
    (Over.homMk (𝟙 W.unop.left) (by rw [Category.id_comp]; exact hψ) :
      W.unop ⟶ Over.mk (ψ ≫ f)).op
    (⟨⟨ψ, s⟩, rfl⟩ :
      ((relocalizePresheafFunctor f).obj G).obj (op (Over.mk (ψ ≫ f))))).symm.trans
      (congrArg (fun t => α.app W t) key))

/-- **`Λ` is the presheaf level `j_!`**: it is left adjoint to restriction along `Over.map f`.

A map `Λ G ⟶ F` is the same thing as a compatible family of maps
`G(W --ψ--> V) → F(W --ψ ≫ f--> U)`, which is a map `G ⟶ j^{-1}F`; that is
`relocalizeToRestricted` and `relocalizeOfRestricted`. -/
def relocalizeAdjunction : relocalizePresheafFunctor f ⊣ relocalizeRestrict f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := relocalizeToRestricted f
          invFun := relocalizeOfRestricted f
          left_inv := relocalizeOfRestricted_relocalizeToRestricted f
          right_inv := relocalizeToRestricted_relocalizeOfRestricted f }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-! ### Passing to sheaves -/

noncomputable section

variable (J : GrothendieckTopology C) [HasWeakSheafify J (Type v)]

variable [HasWeakSheafify (J.over U) (Type v)]
  [((Over.forget U).sheafPushforwardContinuous (Type v) (J.over U) J).IsRightAdjoint]

/-- `presheafFunctorToOverSheafify` inverts the sheafification map, on underlying sheaves.

Stacks 03CD identifies `G ↦ (∐-presheaf of G)^#` with `G ↦ j_{U!}(G^#)`
(`CategoryTheory.OverShriek.sheafifyNatIso`).  Under that identification the map in question
becomes `j_{U!}` applied to `presheafToSheaf(toSheafify)`, which is an isomorphism because
`sheafToPresheaf` is fully faithful. -/
instance isIso_presheafToSheaf_map_presheafFunctor_map_toSheafify
    (P : (Over U)ᵒᵖ ⥤ Type v) :
    IsIso ((presheafToSheaf J (Type v)).map
      ((presheafFunctor (U := U)).map (toSheafify (J.over U) P))) := by
  have key : (sheafifyNatIso (U := U) J).hom.app P ≫
      (presheafToSheaf J (Type v)).map ((presheafFunctor (U := U)).map (toSheafify (J.over U) P)) =
      ((Over.forget U).sheafPullback (Type v) (J.over U) J).map
          ((presheafToSheaf (J.over U) (Type v)).map (toSheafify (J.over U) P)) ≫
        (sheafifyNatIso (U := U) J).hom.app (sheafify (J.over U) P) :=
    ((sheafifyNatIso (U := U) J).hom.naturality (toSheafify (J.over U) P)).symm
  have : IsIso ((sheafifyNatIso (U := U) J).hom.app P ≫
      (presheafToSheaf J (Type v)).map
        ((presheafFunctor (U := U)).map (toSheafify (J.over U) P))) := by
    rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left ((sheafifyNatIso (U := U) J).hom.app P) _

end

end CategoryTheory.OverShriek
