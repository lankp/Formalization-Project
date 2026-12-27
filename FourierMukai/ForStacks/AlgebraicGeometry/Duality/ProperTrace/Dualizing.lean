/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Defs
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekDualizingComplexOfCharts

/-!
# The twisted inverse image of a dualizing complex along a proper morphism

## Main results

* `Stacks.Duality.isDualizingComplex_properShriek`: for a proper morphism `g` to a Noetherian
  scheme, `g^!` maps dualizing complexes to dualizing complexes.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7 (1).
* [Stacks Project, Tag 0AA3](https://stacks.math.columbia.edu/tag/0AA3)
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {Y W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian W]

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), the twisted inverse image, for a proper
morphism.

Source statement: "Let $W$ be a Noetherian scheme with a dualizing complex $\omega^\bullet_W$ and
$g\colon Y \to W$ be a separated morphism of finite type.  Then $g^!\omega^\bullet_W$ is a dualizing
complex on $Y$."

Here `g` is proper and `g^!` is the right adjoint of the derived direct image.  For a separated
morphism of finite type and `g^!` defined by a compactification this is AxiomMath's
`Stacks.Duality.isDualizingComplex_upperShriek_obj` ([Stacks, Tag 0AA3]), from which the statement
follows with `Y` as its own compactification.  The scheme `Y` is Noetherian since `g` is of finite
type; it is an assumption because `g^!` is formed for quasi-compact, quasi-separated schemes. -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, twisted inverse image, proper morphisms)"]
theorem isDualizingComplex_properShriek (g : Y ⟶ W) [IsProper g]
    (K : quasiCoherentDerivedCategory W) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((properShriek g).obj K).obj := by
  have : IsProper (ftsHomToBase g).left := ‹IsProper g›
  have h := isDualizingComplex_upperShriek_obj (ftsHomToBase g)
    (properCompactification (ftsHomToBase g)) K hK
  exact isDualizingComplex_of_iso ((ObjectProperty.ι _).mapIso
    ((upperShriekProperIso (ftsHomToBase g)).app K)) h

end Stacks.Duality
