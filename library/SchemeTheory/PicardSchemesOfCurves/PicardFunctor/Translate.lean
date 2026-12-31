/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/Normalized.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Basic

/-!
# Translations of the Picard functor

Let $X \to S$ be a morphism of schemes. The values of the Picard functor
$\operatorname{Pic}_{X/S}$ are abelian groups, and its restriction maps are additive. An element
$g$ of $\operatorname{Pic}_{X/S}(S)$ gives an automorphism of the functor, the *translation*
$\xi \mapsto g|_T + \xi$.

## Main definitions

* `DCAG.PicardFunctor.baseObj`: the scheme $S$ as an object of the site over $S$.
* `DCAG.PicardFunctor.restrictBase`: the restriction of an element over $S$ to a test scheme.
* `DCAG.PicardFunctor.translate`: the translation by an element over $S$.

## Main results

* `DCAG.PicardFunctor.picardFunctor_map_add`: the restriction maps are additive.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.PicardFunctor

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

/-- The restriction maps of the Picard functor are additive. -/
theorem picardFunctor_map_add {T T' : BigFppfOver B S hS} (g : T' ⟶ T)
    (ξ η : (picardFunctor B hX hS f).obj (op T)) :
    (picardFunctor B hX hS f).map g.op (ξ + η) =
      (picardFunctor B hX hS f).map g.op ξ + (picardFunctor B hX hS f).map g.op η := by
  have hnat (ζ : (picardFunctor B hX hS f).obj (op T)) :
      picardFunctorAddEquiv B hX hS f T' ((picardFunctor B hX hS f).map g.op ζ) =
        (picardAddFunctor B hX hS f).map g.op (picardFunctorAddEquiv B hX hS f T ζ) :=
    ConcreteCategory.congr_hom
      ((picardFunctorIsoPicardAddFunctor B hX hS f).hom.naturality g.op) ζ
  apply (picardFunctorAddEquiv B hX hS f T').injective
  rw [AddEquiv.map_add (picardFunctorAddEquiv B hX hS f T'), hnat, hnat, hnat,
    AddEquiv.map_add (picardFunctorAddEquiv B hX hS f T)]
  exact map_add ((picardAddFunctor B hX hS f).map g.op).hom _ _

/-- The scheme `S` as an object of the site over `S`. It is an abbreviation, so that its structure
morphism is seen to be the identity. -/
abbrev baseObj : BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))

/-- The structure morphism of a test scheme `T`, as a morphism to `S` in the site over `S`. -/
abbrev toBaseObj (T : BigFppfOver B S hS) : T ⟶ baseObj B hS := Over.homMk T.hom

/-- The restriction of an element of `Pic_{X/S}(S)` to a test scheme. It is an abbreviation, so that
the results on the restriction maps apply. -/
abbrev restrictBase (g : (picardFunctor B hX hS f).obj (op (baseObj B hS)))
    (T : BigFppfOver B S hS) : (picardFunctor B hX hS f).obj (op T) :=
  (picardFunctor B hX hS f).map (toBaseObj B hS T).op g

/-- The restriction to `T'` of the restriction of `g` to `T` is the restriction of `g` to `T'`. -/
theorem map_restrictBase (g : (picardFunctor B hX hS f).obj (op (baseObj B hS)))
    {T T' : BigFppfOver B S hS} (φ : T' ⟶ T) :
    (picardFunctor B hX hS f).map φ.op (restrictBase B hX hS f g T) =
      restrictBase B hX hS f g T' := by
  have h : φ ≫ toBaseObj B hS T = toBaseObj B hS T' := Over.OverMorphism.ext (Over.w φ)
  rw [restrictBase, ← Functor.map_comp_apply, ← op_comp, h]

/-- The *translation* `ξ ↦ g + ξ` of the Picard functor by an element `g` of `Pic_{X/S}(S)`. -/
def translate (g : (picardFunctor B hX hS f).obj (op (baseObj B hS))) :
    picardFunctor B hX hS f ≅ picardFunctor B hX hS f :=
  NatIso.ofComponents
    (fun T ↦ (Equiv.addLeft (restrictBase B hX hS f g T.unop :
      (picardFunctor B hX hS f).obj (op T.unop))).toIso) fun {T T'} φ ↦ by
    ext ξ
    exact ((picardFunctor_map_add B hX hS f φ.unop _ ξ).trans
      (congrArg (· + _) (map_restrictBase B hX hS f g φ.unop))).symm

/-- The translation by `g` sends `ξ` to `g + ξ`. -/
theorem translate_hom_app (g : (picardFunctor B hX hS f).obj (op (baseObj B hS)))
    (T : BigFppfOver B S hS) (ξ : (picardFunctor B hX hS f).obj (op T)) :
    (translate B hX hS f g).hom.app (op T) ξ = restrictBase B hX hS f g T + ξ :=
  rfl

/-- The translation by the image of a Picard class `x₀` of `X` sends the image of a Picard class `x`
of `X_T` to the image of the sum of `x` and the pullback of `x₀`. -/
theorem translate_toPicardFunctorHom (T : BigFppfOver B S hS)
    (x₀ : picardAt B hX hS f (baseObj B hS)) (x : picardAt B hX hS f T) :
    (translate B hX hS f (toPicardFunctorHom B hX hS f (baseObj B hS) x₀)).hom.app (op T)
      (toPicardFunctorHom B hX hS f T x) =
      toPicardFunctorHom B hX hS f T (picardMap B hX hS f (toBaseObj B hS T) x₀ + x) := by
  rw [translate_hom_app, map_add]
  exact congrArg (· + _) (map_toPicardFunctorHom B hX hS f (toBaseObj B hS T) x₀)

end DCAG.PicardFunctor

end
