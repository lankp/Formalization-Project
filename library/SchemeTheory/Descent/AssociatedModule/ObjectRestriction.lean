/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/ObjectRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModulePullback
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The associated module of a restriction to an arbitrary object of the big fppf site

`SchemeTheory.Descent.AssociatedModule.OpenRestriction` proves the step Stacks
03DV leaves implicit, `(𝓕|_V)^a ≅ (𝓕^a)|_{(Sch/V)}`, for `V` an **open** of `S`.  This file
proves the same comparison at an **arbitrary object** `T` of the big fppf category over `S`.

The two statements are not the same statement with a wider `V`.  For an open `V` of `S` the
restriction of an `𝒪_S`-module downstairs is restriction to a slice of the *small Zariski site*
of `S`; for an arbitrary `T` the scheme `X` of `T` is not an open subscheme of `S` and the
restriction downstairs is the pullback `f^*𝓕` along the structure morphism `f : X ⟶ S` of `T`.
So the comparison proved here is

    `(f^*𝓕)^a ≅ (𝓕^a)|_{(Sch/S)_fppf / T}`,

the associated module being formed on the small Zariski site of `X` on the left and on that of
`S` on the right.  It is the square of ringed sites

    Opens S  --- f⁻¹ --->  Opens X
       |                      |
    opensToBig            objToBig T
       |                      |
       v                      v
    (Sch/S)  -- Over.star T -->  (Sch/S)/T

whose horizontal isomorphism is the geometric content: the preimage `f⁻¹(V)` of an open of `S`
is the fibre product `T ×_S V`, which in the slice over `T` is the binary product `T ⨯ V`.

For `V : S.Opens` that content came from the *small Zariski site* inclusion preserving finite
limits, `AlgebraicGeometry.BigFppfOver.preservesFiniteLimits_opensToBig`, and there is no
analogue of that for an arbitrary `T`: `T` is not an object of the small Zariski site at all, so
`AlgebraicGeometry.BigFppfOver.opensObjInfIsoProd` has nothing to say about `V ⨯ T`.  What
replaces it is that a morphism *into* an open of `S` is unique and exists exactly when the
structure morphism has range inside that open
(`AlgebraicGeometry.BigFppfOver.subsingleton_hom_opensObj` and
`AlgebraicGeometry.BigFppfOver.homOfRangeLe`), which identifies `T ⨯ V` with `f⁻¹(V)` without
any flatness.  Nothing here is false at an arbitrary object; the flatness in the open case is a
convenience of that case, not a hypothesis of the comparison.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.objScheme` and `AlgebraicGeometry.BigFppfOver.objHom`: the
  scheme `X` of an object `T` of the big fppf category over `S`, and its structure morphism
  `f : X ⟶ S`.

## Main results

* `AlgebraicGeometry.Scheme.Opens.topIso_inv_appTop_of_comp`: restriction along a morphism of
  schemes commutes with the identification `Γ(Y, V) ≅ Γ(V, 𝒪_V)`, which is the ring-level
  content of the square.

## Implementation notes

Nothing is tagged.  This is infrastructure for Stacks 03DX (1), whose covering set is the
*equivalence of categories* it asserts, and for the globalization step
`AlgebraicGeometry.BigFppfOver.EssImageAssociatedModuleQcohLocal`
(`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/EssImageGlobalization.lean:137`), whose
covering family is a family of arbitrary objects of the site — which is exactly why the open
case does not suffice.

The target of the comparison is stated on the slice site `(Sch/S)_fppf / T` rather than on
`(Sch/X)_fppf`.  The two are equivalent as ringed sites — `CategoryTheory.Over.iteratedSliceEquiv`
on the nose for the structure sheaves, which is how `objSliceStructureMap` can be literally
`AlgebraicGeometry.BigFppfOver.structureMap` of `X` — and quasi-coherence transports along that
equivalence by `DCAG.SheafOfModules.isQuasicoherentOnSite_reindex_iff`.  Stating it on the
slice keeps `SheafOfModules.overFunctor` on the right-hand side, which is the functor the
globalization step restricts along.

`AlgebraicGeometry.BigFppfOver.isContinuous_iteratedSliceBackward` is an `inferInstanceAs`
bridge and is *not* found by instance search: its statement mentions `topology B X hX`, whose
`hX` is a proposition that unification cannot recover at the transparency instance search uses.
Every use below therefore introduces it with `haveI`.

`CategoryTheory.Over.star` resists the tactic framework here: `((Over.star T).obj Y).left` is
accepted as `T ⨯ Y` by term elaboration, but `((Over.star T).obj Y).hom` is not accepted as
`prod.fst`, because unfolding it reaches `CategoryTheory.Limits.getLimitCone`, which this
library does not see exposed.  `rw` and `simp only` additionally fail on motives that are only
type-correct at default transparency.  So the comparisons below are built through
`CategoryTheory.Over.forgetAdjStar` rather than through `prod.lift`, and the structure-sheaf
identity is assembled from `congrArg` and `Eq.trans` rather than rewritten.

## References

* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03FH](https://stacks.math.columbia.edu/tag/03FH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Restriction along a morphism commutes with the identification of global functions.**  For
`f : X ⟶ Y` and `V` an open of `Y`, the morphism `f⁻¹(V) ⟶ V` that `f` restricts to carries the
identification `Γ(Y, V) ≅ Γ(V, 𝒪_V)` to `f^♯`.  This is
`AlgebraicGeometry.Scheme.Opens.topIso_inv_appTop` with the inclusion of one open in another
replaced by an arbitrary morphism of schemes. -/
public theorem Scheme.Opens.topIso_inv_appTop_of_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (l : (f ⁻¹ᵁ V).toScheme ⟶ V.toScheme)
    (hl : l ≫ V.ι = (f ⁻¹ᵁ V).ι ≫ f) :
    (V.topIso).inv ≫ l.appTop = f.app V ≫ ((f ⁻¹ᵁ V).topIso).inv := by
  have hres : l = f.resLE V (f ⁻¹ᵁ V) le_rfl := by
    rw [← cancel_mono V.ι, hl, Scheme.Hom.resLE_comp_ι]
  rw [hres, show Scheme.Hom.appTop (Scheme.Hom.resLE f V (f ⁻¹ᵁ V) le_rfl)
      = Scheme.Hom.app (Scheme.Hom.resLE f V (f ⁻¹ᵁ V) le_rfl) ⊤ from rfl,
    Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app, Iso.inv_hom_id_assoc]

end AlgebraicGeometry

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (T : BigFppfOver B S hS)

/-- The scheme of an object of the big fppf category over `S`. -/
public abbrev objScheme : Scheme.{u} := (toScheme B S hS).obj T

/-- The scheme of an object of the big fppf category over `S` is one of the site. -/
public theorem contains_objScheme : B.Contains (objScheme B S hS T) := T.left.2

/-- Passing from the big fppf site of the scheme of `T` to the localization at `T` is
continuous.  This is Mathlib's instance for `CategoryTheory.Over.iteratedSliceBackward`, restated
at `AlgebraicGeometry.BigFppfOver.topology`; instance search does not find it in that form. -/
@[sga "3 IV 4.5.1" "partial"]
public instance isContinuous_iteratedSliceBackward :
    (Over.iteratedSliceBackward T).IsContinuous
      (topology B (objScheme B S hS T) (contains_objScheme B S hS T))
      ((topology B S hS).over T) :=
  inferInstanceAs ((Over.iteratedSliceBackward T).IsContinuous (B.topology.over T.left)
    ((B.topology.over (B.obj hS)).over T))

end AlgebraicGeometry.BigFppfOver

end
