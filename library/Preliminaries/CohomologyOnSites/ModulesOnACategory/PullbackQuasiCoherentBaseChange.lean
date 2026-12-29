/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/PullbackQuasiCoherentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.ModulesOnACategory.PullbackPreservesQuasiCoherent

/-!
# The base-change data of a morphism of ringed topoi on categories

Let `C` and `C'` be categories viewed as sites with the chaotic topology, let `O : Cᵒᵖ ⥤ RingCat`
and `O' : C'ᵒᵖ ⥤ RingCat` be sheaves of rings on them with commutative section rings, and let a
functor `F : C' ⥤ C` together with `φ : F⁻¹O ⟶ O'` be the datum of a morphism of ringed topoi
`g : (Sh(C'), O') → (Sh(C), O)`.

Three derived base changes are attached to this situation: `- ⊗^L_{O(V)} O(U)` along a
restriction homomorphism of `O`, the same for `O'`, and `- ⊗^L_{O(F U')} O'(U')` along the
structure homomorphism of `g` at an object `U'` of `C'`. Each is characterized as the left
adjoint of the corresponding derived restriction of scalars, and each is constructed here from
derived extension of scalars along a homomorphism of commutative rings. In particular the
cartesian condition on `D(O)` and on `D(O')`, and the base-change square of `g`, are all available
with no base-change datum assumed.

## Main definitions

* `DCAG.ModulesOnACategory.PullbackQuasiCoherentBaseChange.dBaseChange`: derived base change
  `- ⊗^L_R S` along a homomorphism `R ⟶ S` of rings with commutative underlying rings.
* `DCAG.ModulesOnACategory.PullbackQuasiCoherentBaseChange.baseChangeDataOfComm`: the derived
  base-change datum of a sheaf of rings with commutative section rings, in an arbitrary module
  universe.

## Main results

* `DCAG.ModulesOnACategory.PullbackQuasiCoherentBaseChange.dBaseChangeAdj`: derived base change
  along a homomorphism of commutative rings is left adjoint to derived restriction of scalars.

## Implementation notes

Derived extension of scalars is available for homomorphisms of *commutative* rings only, extension
of scalars along a homomorphism of general rings being absent from the ambient library.
Accordingly the constructions below carry the hypothesis that every section ring of `O` and of
`O'` is commutative, which is the standing convention of the source; the ring objects themselves
stay in `RingCat`, as in the statement of the cartesian condition, and the commutative structure
is introduced locally where the tensor product requires it. This is the same arrangement as for
the base-change datum of a single sheaf of rings, which this file reproduces in an arbitrary
module universe and over an arbitrary ring universe: the two-site situation forces the module
universe to contain both site universes, so the datum of `O` is needed in the module universe of
`C'` and conversely, which fixes a module universe different from the one either site determines
on its own.

What is not constructed here is the derived pullback `Lg^*` itself, which stays the datum
`DerivedPullbackData`, carrying the functor together with the computation
`RΓ(U', Lg^*K) ≅ RΓ(F U', K) ⊗^L_{O(F U')} O'(U')` of its derived sections and the compatibility
of that computation with the canonical derived restriction maps. So `isQC_Lpullback_of_comm`,
which carries the attribute of Lemma 21.43.10, proves that lemma only for a derived pullback
supplied with its sections computation: what is established is the implication from that
computation to the preservation of the cartesian condition.

UNIVERSES. `dBaseChange` is stated with the module universe written as `max t r`, `r` being the
ring universe: derived extension of scalars along a homomorphism of rings in `Type r` produces
modules in `max t r` for an arbitrary `t`, and every application below chooses `t` so that
`max t r` is the module universe of the ambient derived category. For the datum of `O` that
universe is `max u v r w` with `w` the module universe parameter of `D(O)`, so `t` is `max u v w`;
for the structure homomorphisms of `g` it is `max u v u' v' r`, the smallest universe containing
both site universes and the ring universe, so `t` is `max u v u' v'`.

## References

* [Stacks Project, Lemma 21.43.10 (Tag 0GZ1)](https://stacks.math.columbia.edu/tag/0GZ1)
* [Stacks Project, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open DCAG.ModulesOnACategory.QuasiCoherentEquivalence
open DCAG.ModulesOnACategory.CartesianObjects (commRingOfComm dRestrictCompIso)
open DCAG.ModulesOnACategory.PullbackPreservesQuasiCoherent

universe r v u v' u' t w

namespace DCAG.ModulesOnACategory.PullbackQuasiCoherentBaseChange

attribute [local instance] HasDerivedCategory.standard

section Rings

variable {R S : RingCat.{r}} (ψ : R ⟶ S) (hR : ∀ x y : R, x * y = y * x)
  (hS : ∀ x y : S, x * y = y * x)

/-- **Derived base change along a homomorphism of rings with commutative underlying rings.** The
total left derived functor `- ⊗^L_R S : D(R) ⥤ D(S)` of extension of scalars along `ψ`. -/
def dBaseChange :
    DerivedCategory (ModuleCat.{max t r} R) ⥤ DerivedCategory (ModuleCat.{max t r} S) :=
  let := commRingOfComm R hR
  let := commRingOfComm S hS
  (totalDerivedExtensionScalars.{r, r, t} ψ.hom).functor

/-- **Tag 0GMT.** Derived base change along `ψ` is left adjoint to derived restriction of scalars
along `ψ`, which is what characterizes it up to unique natural isomorphism. -/
def dBaseChangeAdj : dBaseChange.{r, t} ψ hR hS ⊣ dRestrictScalars.{r, max t r} ψ := by
  let := commRingOfComm R hR
  let := commRingOfComm S hS
  have : Functor.IsLeftDerivedFunctor
      (totalDerivedExtensionScalars.{r, r, t} ψ.hom).functor
      (show DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{r, r, t} ψ.hom).functor ⟶
          (ModuleCat.extendScalars ψ.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q from
        (totalDerivedExtensionScalars.{r, r, t} ψ.hom).comparison)
      (HomologicalComplex.quasiIso (ModuleCat.{max t r} R) (ComplexShape.up ℤ)) :=
    (totalDerivedExtensionScalars.{r, r, t} ψ.hom).isLeftDerived
  exact derivedExtensionScalarsAdjunction.{r, r, t} ψ.hom
    (totalDerivedExtensionScalars.{r, r, t} ψ.hom).functor
    (totalDerivedExtensionScalars.{r, r, t} ψ.hom).comparison

end Rings

section OneSite

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})
  (hO : ∀ (U : Cᵒᵖ) (x y : O.obj U), x * y = y * x)

/-- **Tag 0GYV, base-change datum, over arbitrary ring and module universes.** The derived
extension-of-scalars functors along all restriction homomorphisms of `O`, with their adjunctions
to derived restriction of scalars and their composition isomorphisms. The functoriality
isomorphism of tag 0FNG is obtained by conjugating the composition isomorphism of the right
adjoints. -/
def baseChangeDataOfComm : BaseChangeData.{w} O where
  baseChange a := dBaseChange.{r, max u v w} (O.map a) (hO _) (hO _)
  baseChangeAdj a := dBaseChangeAdj.{r, max u v w} (O.map a) (hO _) (hO _)
  baseChangeComp a b :=
    (conjugateIsoEquiv
      ((dBaseChangeAdj.{r, max u v w} (O.map a) (hO _) (hO _)).comp
        (dBaseChangeAdj.{r, max u v w} (O.map b) (hO _) (hO _)))
      (dBaseChangeAdj.{r, max u v w} (O.map (a ≫ b)) (hO _) (hO _))).symm
      (dRestrictCompIso.{r, u, v, w} O a b)

end OneSite

end DCAG.ModulesOnACategory.PullbackQuasiCoherentBaseChange

end
