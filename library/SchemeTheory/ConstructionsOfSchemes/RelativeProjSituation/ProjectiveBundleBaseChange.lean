/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ProjectiveBundleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBundle.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing
public import SchemeTheory.ConstructionsOfSchemes.SymmetricPullback.Scheme

/-!
# Base change of a projective bundle

Let `g : X ⟶ Y` be a morphism of schemes, `E` a quasi-coherent sheaf of modules on `Y` and `E'`
a quasi-coherent sheaf of modules on `X` identified with `g^*E`. This file proves that

```
𝐏(E')  ⟶  𝐏(E)
  |          |
  v          v
  X    ⟶     Y
```

is cartesian: the projective bundle of a pullback *is* the base change of the projective bundle.

The two inputs are
`DCAG.RelativeProj.Situation.isPullback_relativeProjBaseChange` — the base change of a relative
`Proj` along a morphism of base schemes, given an identification of the graded algebras — and
`DCAG.RelativeProj.symmetricSituationPullbackPieceIso`, Stacks tag 01CI for the symmetric
algebra, which supplies that identification degreewise. What this file adds is the assembly of
the latter into the *unital homomorphism of sheaves of graded algebras* that the former consumes.

## Main definitions

* `DCAG.RelativeProj.symmetricSituationPullbackHom`: the identification
  `g^*Sym(E) ⟶ Sym(E')` as a `SheafOfModules.GradedAlgebra.UnitalHom`.
* `DCAG.RelativeProj.projectiveBundleBaseChange`: the comparison morphism `𝐏(E') ⟶ 𝐏(E)`.

## Main results

* `DCAG.RelativeProj.isPullback_projectiveBundleBaseChange`: **the square above is
  cartesian.**
* `DCAG.RelativeProj.projectiveBundleBaseChangeIso_hom_fst` and `_hom_snd`: the comparison
  isomorphism sits over `𝐏(E)` and over `X`.
* `DCAG.RelativeProj.isPullback_projectiveBundleToBase_baseChange` and
  `DCAG.RelativeProj.projectiveBundleBaseChangeIsoFlip_hom_fst` and `_hom_snd`: the same
  square and the same two equations for `pullback g (projectiveBundleToBase Y E)`.

## Why both orientations of the fibre product

`pullback f h` and `pullback h f` are different objects — canonically isomorphic, but not the
same term — so a comparison isomorphism with one of them does not typecheck against the other.
The two are therefore both stated, each from the corresponding orientation of the one cartesian
square by `CategoryTheory.IsPullback.flip`; nothing but `IsPullback.isoPullback_hom_fst` and
`_hom_snd` is involved. Which orientation a consumer needs is fixed by *which* projection it
wants to name: a statement that pins the comparison down by its projection to the new base
needs `pullback.fst g π`, and so needs `projectiveBundleBaseChangeIsoFlip`.

## Implementation notes

The three fields of the unital homomorphism are available without any new mathematics. The
degreewise components are the isomorphisms of
`DCAG.RelativeProj.symmetricSituationPullbackPieceIso`, and no transport is needed because
`DCAG.Conormal.gradedPullback_piece` holds by `rfl` and
`DCAG.RelativeProj.symmetricSituation_algebra` identifies the algebra of the symmetric
situation with `SheafOfModules.sheafifiedSymmetricAlgebra`, also by `rfl`. Multiplicativity and
the unit law are `DCAG.RingedSpace.pullbackSymmetricPieceIso_mul` and `_one`, which are stated
for arbitrary homogeneous local sections over an arbitrary open and so are exactly the two
fields, not a weaker sectionwise form.

**The two situations must be supplied by name.** Written as
`Situation.isPullback_relativeProjBaseChange g Φ hΦ`, leaving `s` and `s'` to be inferred from
`g : X ⟶ Y`, elaboration dies at `isDefEq` on the 200000-heartbeat budget: the unifier is asked
to solve `?s'.base ≡ X` with `?s'` still a metavariable. Passing
`(s := symmetricSituationOfQuasicoherent Y E)` and
`(s' := symmetricSituationOfQuasicoherent X E')` removes the whole cost. The statement itself is
cheap in either spelling.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.RelativeProj

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Y.Modules) [E.IsQuasicoherent]
  (E' : X.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The identification of the graded algebra of the projective-bundle situation of `E'` with the
pullback along `g` of that of `E`, as a unital homomorphism of sheaves of graded algebras. This
is the datum `DCAG.RelativeProj.Situation.isPullback_relativeProjBaseChange` consumes. -/
public def symmetricSituationPullbackHom :
    SheafOfModules.GradedAlgebra.UnitalHom
      (DCAG.Conormal.gradedPullback g (symmetricSituationOfQuasicoherent Y E).algebra)
      (symmetricSituationOfQuasicoherent X E').algebra where
  app n := (symmetricSituationPullbackPieceIso g E E' hE n).hom
  map_mul i j U x y :=
    DCAG.RingedSpace.pullbackSymmetricPieceIso_mul g.toLRSHom.toShHom
      (SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra
        (Opens.grothendieckTopology ↥Y) E)
      (SheafOfModules.GradedAlgebra.isSymmetricAlgebra_ofIso hE.symm
        (SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra
          (Opens.grothendieckTopology ↥X) E')) i j U x y
  map_one U :=
    DCAG.RingedSpace.pullbackSymmetricPieceIso_one g.toLRSHom.toShHom
      (SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra
        (Opens.grothendieckTopology ↥Y) E)
      (SheafOfModules.GradedAlgebra.isSymmetricAlgebra_ofIso hE.symm
        (SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra
          (Opens.grothendieckTopology ↥X) E')) U

/-- The identification of graded algebras is an isomorphism in every degree. -/
public instance isIso_symmetricSituationPullbackHom_app (n : ℤ) :
    IsIso ((symmetricSituationPullbackHom g E E' hE).app n) :=
  (symmetricSituationPullbackPieceIso g E E' hE n).isIso_hom

/-- **The base-change comparison morphism of projective bundles**, `𝐏(E') ⟶ 𝐏(E)`. -/
public def projectiveBundleBaseChange : projectiveBundle X E' ⟶ projectiveBundle Y E :=
  Situation.relativeProjBaseChange
    (s := symmetricSituationOfQuasicoherent Y E) (s' := symmetricSituationOfQuasicoherent X E')
    g (symmetricSituationPullbackHom g E E' hE)
    (fun m => isIso_symmetricSituationPullbackHom_app g E E' hE (m : ℤ))

/-- **The projective bundle of a pullback is the base change of the projective bundle.** For
`g : X ⟶ Y`, a quasi-coherent `E` on `Y` and a quasi-coherent `E'` on `X` identified with `g^*E`,
the square formed by the comparison morphism, the two projections and `g` is cartesian. -/
public theorem isPullback_projectiveBundleBaseChange :
    IsPullback (projectiveBundleBaseChange g E E' hE) (projectiveBundleToBase X E')
      (projectiveBundleToBase Y E) g :=
  Situation.isPullback_relativeProjBaseChange
    (s := symmetricSituationOfQuasicoherent Y E) (s' := symmetricSituationOfQuasicoherent X E')
    g (symmetricSituationPullbackHom g E E' hE)
    (fun m => isIso_symmetricSituationPullbackHom_app g E E' hE (m : ℤ))

/-- The comparison morphism of projective bundles is a morphism over `g`. -/
public theorem projectiveBundleBaseChange_comp_projectiveBundleToBase :
    projectiveBundleBaseChange g E E' hE ≫ projectiveBundleToBase Y E =
      projectiveBundleToBase X E' ≫ g :=
  (isPullback_projectiveBundleBaseChange g E E' hE).w

/-! ### The same square with the base morphism as its first leg

The fibre product `pullback g (projectiveBundleToBase Y E)` is a different object from
`pullback (projectiveBundleToBase Y E) g`, and it is the one over which the comparison is
characterised by its *base* projection. Everything here is the cartesian square above read in
the other orientation. -/

/-- **The base-change square of projective bundles, with the base morphism as its first leg.**
`𝐏(E')` is the fibre product of `g` and the projection of `𝐏(E)`. -/
public theorem isPullback_projectiveBundleToBase_baseChange :
    IsPullback (projectiveBundleToBase X E') (projectiveBundleBaseChange g E E' hE) g
      (projectiveBundleToBase Y E) :=
  (isPullback_projectiveBundleBaseChange g E E' hE).flip

end DCAG.RelativeProj

end
