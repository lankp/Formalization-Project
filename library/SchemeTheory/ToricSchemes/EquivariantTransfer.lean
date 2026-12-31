/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.EquivariantTransfer.Defs
public import SchemeTheory.ToricSchemes.StableOpen

/-!
# Toric varieties which share an open subscheme

Let $Z$ be a toric variety with torus $T$ and $W \subseteq Z$ an open subscheme which contains $T$
and is stable under $T$. An equivariant open immersion of $W$ into a normal variety with an action
of $T$ makes this variety a toric variety with torus $T$.

## Main results

* `DCAG.Toric.IsToricVariety.comp_of_isModHom`: the resulting toric variety.

## Tags

toric variety, equivariant morphism
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {T Z Z' : Over (Spec (.of k))}

@[reassoc (attr := simp)]
theorem liftOverOpen_comp (i : T ⟶ Z) (W : Z.left.Opens) (h : Set.range i.left ⊆ W) :
    liftOverOpen i W h ≫ overOpenι W = i :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι _ _)

variable [GrpObj T] [ModObj T Z] [ModObj T Z']

/-- Let $Z$ be a toric variety with torus $T$ and $W$ a stable open subscheme which contains $T$. If
$g$ is an equivariant open immersion of $W$ into a normal variety $Z'$ with an action of $T$, then
$Z'$ is a toric variety with torus $T$. -/
theorem IsToricVariety.comp_of_isModHom (i : T ⟶ Z) [hi : IsToricVariety i] {W : Z.left.Opens}
    (hW : IsStable T W) (h : Set.range i.left ⊆ W) [IsVariety k Z'.hom] [IsNormal Z'.left]
    (g : overOpen W ⟶ Z') [IsOpenImmersion g.left]
    (hg : letI := hW.modObj; IsModHom T g) :
    IsToricVariety (liftOverOpen i W h ≫ g) := by
  let := hW.modObj
  have hι : ModObj.smul (M := T) (X := overOpen W) ≫ overOpenι W =
      T ◁ overOpenι W ≫ ModObj.smul (M := T) (X := Z) := hW.isModHom_overOpenι.smul_hom
  have hg' : ModObj.smul (M := T) (X := overOpen W) ≫ g =
      T ◁ g ≫ ModObj.smul (M := T) (X := Z') := hg.smul_hom
  have h1 : IsOpenImmersion i.left := hi.toIsOpenImmersion
  have h2 : IsOpenImmersion (liftOverOpen i W h).left := by
    have : IsOpenImmersion ((liftOverOpen i W h).left ≫ W.ι) := by
      rw [show (liftOverOpen i W h).left ≫ W.ι = i.left from IsOpenImmersion.lift_fac _ _ _]
      exact h1
    exact IsOpenImmersion.of_comp _ W.ι
  have h3 : μ[T] ≫ liftOverOpen i W h =
      T ◁ liftOverOpen i W h ≫ ModObj.smul (M := T) (X := overOpen W) := by
    rw [← cancel_mono (overOpenι W), Category.assoc, liftOverOpen_comp, hi.mul_comp,
      Category.assoc, hι, ← whiskerLeft_comp_assoc, liftOverOpen_comp]
  have h4 : IsOpenImmersion (liftOverOpen i W h ≫ g).left := by
    rw [Over.comp_left]
    infer_instance
  exact { mul_comp := by
            rw [reassoc_of% h3, hg', ← whiskerLeft_comp_assoc] }

end DCAG.Toric
