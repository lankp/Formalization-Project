/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorHomAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomMonoidalComparison
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomVariance

/-!
# The tensor--internal-Hom adjunction for sheaves of modules

Let `O` be a sheaf of commutative rings on a site `(C, J)` and let `F` be a sheaf of
`O`-modules. For sheaves of `O`-modules `G`, `H`, morphisms out of the sheaf tensor product
are canonically identified with morphisms into the internal Hom sheaf of Stacks 03EM,

`Hom(F ⊗_O G, H) = Hom(G, Hom_O(F, H))`,

naturally in `G` and in `H`. This is the sheaf clause of Stacks 03EO, recorded here as an
adjunction: tensoring by `F` is left adjoint to internal Hom out of `F`.

The mathematics is the presheaf clause of Stacks 03EO
(`DCAG.PresheafOfModules.InternalHom.presheafTensorHomAdjunction`) plus two formal facts: the
sheaf tensor product is the sheafification of the presheaf tensor product, and the internal Hom
of Stacks 03EM is *already* a sheaf. Composing the presheaf adjunction with the sheafification
adjunction gives an adjunction with left adjoint on presheaves of modules; restricting it along
the fully faithful forgetful functor from sheaves of modules then lands it where it is wanted,
because the right adjoint of the composite already takes values in sheaves on the nose.

## Main definitions

* `DCAG.SheafOfModules.InternalHom.sheafifyForgetAdjunction`: the sealed sheafification
  adjunction for modules, with the plain forgetful functor as right adjoint.
* `DCAG.SheafOfModules.InternalHom.tensorLeftAdjunction`: the adjunction re-seated so that
  its left adjoint is the tensor product of the monoidal structure on sheaves of modules.

## Main results

* `DCAG.SheafOfModules.InternalHom.sheafTensorHomAdjunction`: **the sheaf clause of Stacks
  03EO.** `(DCAG.SheafOfModules.Tensor.sheafTensor R).obj F` is left adjoint to
  `internalHomSecondFunctor J R F`.
* `DCAG.SheafOfModules.InternalHom.ihomIsoInternalHomSecondFunctor` and
  `ihomIsoInternalHom`: the internal hom of the monoidal closed structure on sheaves of
  modules is Stacks 03EM's internal Hom sheaf.

## Implementation notes

The construction uses the sealed sheafification
`DCAG.SheafOfModules.Tensor.sheafification R` (the last factor of
`DCAG.SheafOfModules.Tensor.sheafTensor R`) and rests on two defeq identifications, each a
single `rfl`:

* `(DCAG.SheafOfModules.Tensor.sheafTensor R).obj F` is
  `SheafOfModules.forget _ ⋙ tensorLeft F.val ⋙ DCAG.SheafOfModules.Tensor.sheafification R`,
  which is the `comm1` of `Adjunction.restrictFullyFaithful`.
* the right adjoint of the composite adjunction,
  `SheafOfModules.forget _ ⋙ internalHomSecondFunctor R.obj F.val`, *equals*
  `internalHomSecondFunctor J R F ⋙ SheafOfModules.forget _`, which is the `comm2`. Both
  `comm1` and `comm2` are therefore `Iso.refl`, and nothing about either construction is
  unfolded beyond that.

The sheafification adjunction enters as `sheafifyForgetAdjunction`, the sealed adjunction
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction` whose right adjoint is the plain
forgetful functor, so no declaration here crosses the `restrictScalars (𝟙 _)` spelling of the
right adjoint of Mathlib's `PresheafOfModules.sheafificationAdjunction`.

Two monoidal structures on sheaves of modules are in play, as in
`library/Preliminaries/ModulesOnSites/Sheaf/MonoidalSheafTensor.lean`: the localized one,
whose `curriedTensor` is `Localization.Monoidal.tensorBifunctor`, and the re-seated one, whose
`curriedTensor` *is* `DCAG.SheafOfModules.Tensor.sheafTensor R`. The adjunction is proved for
`DCAG.SheafOfModules.Tensor.sheafTensor R`, which is the re-seated `tensorLeft` by `rfl`
(`tensorLeft_sheafTensor`); the localized form `tensorLeftAdjunction` is obtained from it by
`SheafOfModules.sheafTensorIsoApp`. `MonoidalClosed.ihom` is the same functor for both
structures (`CategoryTheory.MonoidalCategory.reseatClosed` re-uses it).

The statements below are at ring universe `max u v` and module universe `max u v` for a site
with objects in `Type u` and morphisms in `Type v`, the universes at which
`DCAG.PresheafOfModules.InternalHom.presheafTensorHomAdjunction` is stated and at which the
monoidal structure on sheaves of modules (`SheafOfModules.monoidalCategorySheafTensor`) is
available.

## References

* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open DCAG.PresheafOfModules.InternalHom

noncomputable section

universe v u

namespace DCAG.SheafOfModules.InternalHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J CommRingCat.{max u v})
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- **The sheafification adjunction for sheaves of modules, in the forgetful spelling.** The
sealed sheafification `DCAG.SheafOfModules.Tensor.sheafification R`, the last factor of
`DCAG.SheafOfModules.Tensor.sheafTensor R`, is left adjoint to the plain forgetful functor:
this is `DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction`, which erases the
restriction of scalars along an identity from the right adjoint of Mathlib's adjunction once, at
the functor level. -/
def sheafifyForgetAdjunction :
    DCAG.SheafOfModules.Tensor.sheafification.{_, _, _, max u v} R ⊣
      _root_.SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R) :=
  DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R

variable (F : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))

/-- **Stacks 03EO, sheaf case.** Tensoring by the sheaf of modules `F` is left adjoint to the
internal-Hom functor with source `F`. Packaging the canonical correspondence
`Hom(F ⊗_O G, H) = Hom(G, Hom_O(F, H))` as an adjunction records its naturality in both
remaining variables.

The presheaf clause of Stacks 03EO is composed with the sheafification adjunction and the
result restricted along the fully faithful forgetful functor; this is legitimate because the
right adjoint of the composite already takes values in sheaves, the internal Hom of Stacks
03EM being a sheaf as soon as its target is. -/
def sheafTensorHomAdjunction :
    (DCAG.SheafOfModules.Tensor.sheafTensor R).obj F ⊣
      internalHomSecondFunctor.{v, u, max u v, u} J R F :=
  Adjunction.restrictFullyFaithful
    ((tensorLeftInternalHomAdjunction R.obj F.val).comp (sheafifyForgetAdjunction R))
    (_root_.SheafOfModules.fullyFaithfulForget _) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)

/-- **Stacks 03EO, sheaf case, for the re-seated monoidal structure.** The same adjunction read
with `F ⊗_O -` spelled as the `tensorLeft` of the monoidal structure on sheaves of modules
whose tensor product is `DCAG.SheafOfModules.Tensor.sheafTensor`. -/
def reseatedTensorLeftAdjunction :
    @tensorLeft _ _ (_root_.SheafOfModules.monoidalCategorySheafTensor R) F ⊣
      internalHomSecondFunctor.{v, u, max u v, u} J R F :=
  sheafTensorHomAdjunction R F

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.monoidalClosed

/-- **Stacks 03EO, sheaf case, for the localized monoidal structure.** The adjunction with its
left adjoint re-seated along `SheafOfModules.sheafTensorIsoApp`, so that it is `tensorLeft F`
for the monoidal structure obtained by localizing the one on presheaves of modules. This is the
handedness and the structure for which `MonoidalClosed.ihom` is defined. -/
def tensorLeftAdjunction :
    tensorLeft F ⊣ internalHomSecondFunctor.{v, u, max u v, u} J R F :=
  Adjunction.ofNatIsoLeft (sheafTensorHomAdjunction R F)
    (_root_.SheafOfModules.sheafTensorIsoApp R F).symm

/-- **The internal hom of sheaves of modules is the internal Hom sheaf.** The internal hom of
the monoidal closed structure on sheaves of `O`-modules and Stacks 03EM's internal Hom sheaf out
of `F` are both right adjoint to `F ⊗_O -`, so they agree as functors.

The internal hom is unchanged by re-seating the monoidal structure
(`CategoryTheory.MonoidalCategory.reseatClosed`), so this identifies the internal hom of either
structure on sheaves of modules. -/
def ihomIsoInternalHomSecondFunctor :
    ihom F ≅ internalHomSecondFunctor.{v, u, max u v, u} J R F :=
  Adjunction.rightAdjointUniq (ihom.adjunction F) (tensorLeftAdjunction R F)

/-- **The internal hom of sheaves of modules is the internal Hom sheaf, object level.** The
internal hom `(ihom F).obj G` of the monoidal closed structure on sheaves of `O`-modules is the
internal Hom sheaf of Stacks 03EM, whose sections over `U` are the morphisms `F|_U ⟶ G|_U` of
`O|_U`-modules on the slice site. -/
def ihomIsoInternalHom
    (G : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (ihom F).obj G ≅ (internalHomSecondFunctor.{v, u, max u v, u} J R F).obj G :=
  (ihomIsoInternalHomSecondFunctor R F).app G

end DCAG.SheafOfModules.InternalHom

end

end
