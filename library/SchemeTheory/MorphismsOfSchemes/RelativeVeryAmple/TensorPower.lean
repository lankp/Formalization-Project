/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeVeryAmple/TensorPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ampleness and tensor powers: the isomorphism invariance, and half of Stacks Tag 01PT

Three facts about `DCAG.Ample.IsAmple` that the ampleness theory in this repository records as
missing, and that the relative-ampleness/relative-very-ampleness comparison of Stacks Tags 01VN
and 01VU consumes.

* **Ampleness depends only on the isomorphism class of the module.**
  `library/SchemeTheory/MorphismsOfSchemes/RelativeAmple/Basic.lean` states in its module
  documentation
  that "ampleness is not known in the repository to depend only on the isomorphism class of the
  module", and works around that for a unit-isomorphic module by transporting a global basis
  degreewise. The general statement is `DCAG.RelativeVeryAmple.isAmple_congr` below, and the
  relative one is `DCAG.RelativeVeryAmple.isRelativelyAmple_congr`.
* **Half of Stacks Tag 01PT**: if `L ^⊗ d` is ample for some `d ≥ 1` then `L` is ample, absolutely
  (`DCAG.RelativeVeryAmple.isAmple_of_isAmple_tensorPowModule`) and relative to a morphism
  (`DCAG.RelativeVeryAmple.isRelativelyAmple_of_isRelativelyAmple_tensorPowModule`). Tag 01PT is
  listed under "What is not done" in
  `library/SchemeTheory/PropertiesOfSchemes/AmpleTheory/Basic.lean`. The
  relative form is the implication (2) ⟹ (1) of Stacks Tag 01VU once Tag 01VN is available; see
  the sibling file `library/SchemeTheory/MorphismsOfSchemes/RelativeVeryAmple/Basic.lean`.
* **Pullback commutes with the tensor powers of an invertible module**,
  `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso`. This is Stacks Tag 01CD iterated.
  `library/SchemeTheory/PropertiesOfSchemes/AmpleLocallyClosed/Basic.lean` names
  `(i^* L) ^⊗ n ≅ i^* (L ^⊗ n)` as one of the reasons its Tag 0H78 input has to be taken as a
  hypothesis; that isomorphism is proved here.

## Main definitions

* `DCAG.RelativeVeryAmple.tensorModules`: the tensor product of two `𝒪_X`-modules, at the
  spelling `DCAG.Ample.tensorPowModuleAddIso` is stated in. An `abbrev`, so that it unifies with
  both that spelling and `DCAG.RingedSpace.tensorSheaf`.
* `DCAG.RelativeVeryAmple.tensorModulesMapIso`: functoriality of the tensor product in both
  arguments.
* `DCAG.RelativeVeryAmple.pullbackTensorModulesIso`: **Stacks Tag 01CD** on a morphism of
  schemes.
* `DCAG.RelativeVeryAmple.tensorPowModuleCongr`: reindexing of the tensor powers along an
  equality of exponents.
* `DCAG.RelativeVeryAmple.tensorPowModuleIsoOfIso`: isomorphic invertible modules have
  isomorphic tensor powers, in every nonnegative degree.
* `DCAG.RelativeVeryAmple.tensorPowModulePowIso`: `(L ^⊗ d) ^⊗ n ≅ L ^⊗ (d * n)`.
* `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso`: `f^* (L ^⊗ n) ≅ (f^* L) ^⊗ n`.

## Main results

* `DCAG.RelativeVeryAmple.isAmpleForPowers_congr_nat`: the ampleness predicate only looks at the
  nonnegative degrees of its family, so a degreewise isomorphism in nonnegative degrees already
  transfers it. This is what makes the three results above reachable with no statement about the
  negative powers.
* `DCAG.RelativeVeryAmple.isAmple_congr`, `isRelativelyAmple_congr`: ampleness and relative
  ampleness are invariants of the isomorphism class.
* `DCAG.RelativeVeryAmple.stacksIsInvertible`,
  `isEquivalence_tensorRightFunctor_of_isInvertibleModule`: the two hypotheses Tag 01CU's own
  tensor powers are stated with, supplied from the ampleness theory's invertibility class.
* `DCAG.RelativeVeryAmple.isAmple_of_isAmple_tensorPowModule`,
  `isRelativelyAmple_of_isRelativelyAmple_tensorPowModule`: half of Stacks Tag 01PT.

## Implementation notes

**Only the nonnegative powers are ever compared.** `DCAG.Ample.IsAmpleForPowers` quantifies over
`n : ℕ` and uses its family at `(n : ℤ)`, so `DCAG.Ample.isAmpleForPowers_congr`, which asks for
an isomorphism in every *integer* degree, is stronger than anything the predicate can consume.
`DCAG.RelativeVeryAmple.isAmpleForPowers_congr_nat` asks only for the nonnegative degrees. That
matters: `(L ^⊗ d) ^⊗ n ≅ L ^⊗ (d n)` and `f^* (L ^⊗ n) ≅ (f^* L) ^⊗ n` are proved by induction on
`n`, so they reach exactly the nonnegative degrees; in a negative degree both would need a
comparison of the chosen tensor inverses, which is a different argument and is not needed here.

**No monoidal instance is used anywhere, and that is deliberate.** `DCAG.SheafInternalHom`'s
`monoidalCategory` and `braidedCategory` are `def`s, and bringing them in as local
instances does *not* make `A ⊗ B` elaborate for `A B : X.Modules`: they are stated for
`SheafOfModules (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)`, `Scheme.Modules`
  is a `def` that instance search
does not unfold, and the search fails with `MonoidalCategoryStruct X.Modules`. So every step below
is taken in the `DCAG.SheafOfModules.TensorSheafification.tensorSheaf` spelling instead, through
`DCAG.RelativeVeryAmple.tensorModules`. Two consequences, both good: the inductive steps are
`DCAG.Ample.tensorPowModuleAddIso` at `(n, 1)` rather than
`AlgebraicGeometry.SheafOfModules.tensorPowSuccIso`, which is monoidal-spelled; and every
declaration in this file has an instance-free type, so no consumer needs a local instance either.

**Functoriality comes from the bifunctor, and the bifunctor is used curried.**
`DCAG.SheafOfModules.Tensor.sheafTensor` is a curried bifunctor, and
`DCAG.RelativeVeryAmple.tensorModulesMapIso` is the composite of its two legs: `Functor.mapIso`
in the left variable, read at `B` by `CategoryTheory.Iso.app`, followed by `Functor.mapIso` of
`(sheafTensor _).obj A'` in the right variable. That composite's `hom` is the morphism the
uncurried bifunctor would produce from a `CategoryTheory.Iso.prod` — `Functor.uncurry`'s `map` on
a pair is `(F.map f.1).app X.2 ≫ (F.obj Y.1).map f.2`, which is these two legs in this order — so
nothing is lost by not uncurrying.

Uncurrying is in fact not usable here: `Functor.mapIso` of
`Functor.uncurry.obj (sheafTensor _)` at an `Iso.prod` has to unify the product category over
`SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, _⟩)` with
`X.Modules × X.Modules`, and `Tensor.ringSheaf` is a plain `def` — unlike
`DCAG.RingedSpace.structureSheafRing`, which carries `@[instance_reducible]` — so the two
category instances have no reducible path between them and the comparison exhausts the heartbeat
budget in `whnf`. Pinning the universes and spelling the sheaf argument exactly as
`tensorModules` spells it does not help; only dropping the product category does. Each leg on its
own merely applies a functor to an object, which is the one unification `tensorModules` already
pays. This is also why `DCAG.RelativeVeryAmple.tensorModules` is an `abbrev`: the two spellings
have to unify when the isomorphisms are composed.

**Reindexing is `eqToIso`, and is only ever composed.** The exponent bookkeeping
`↑(n + 1) = ↑n + 1` and `d * ↑n + d = d * ↑(n + 1)` is carried by
`DCAG.RelativeVeryAmple.tensorPowModuleCongr`, an `eqToIso`; as in
`library/SchemeTheory/MorphismsOfSchemes/AmpleProjectiveImmersion/Basic.lean` it is composed in
`Iso` and
never asked to convert, so no transport of `tensorPowModule` is forced open. Each equation is given
by an explicit `show`: left to be solved from the surrounding composition the exponent is a
metavariable and `push_cast` reports being stuck on it.

**Stacks Tag 01CD is used at the scheme-level spelling directly.**
`DCAG.PullbackTensorIso.pullbackTensorIso` is stated for a morphism of ringed spaces and
`DCAG.RingedSpace.tensorSheaf`; for a scheme those are the same objects as
`RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom` and
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf X.presheaf _`, which was checked by
  elaborating the identity, so no bridge
is needed.

## What is not done

The converse half of Stacks Tag 01PT — that `L` ample implies `L ^⊗ d` ample — is not proved. It
needs a global section of `L ^⊗ (d n)` with the same nonvanishing locus as a given global section
of `L ^⊗ n`, that is the `d`-th power of a section, and the product formula
`DCAG.SectionProduct.nonvanishingLocus_mul` is stated for the elements of the graded ring of
sections (`DCAG.GradedSections.powSections`) rather than for arbitrary global sections, so a
surjection of `DCAG.GradedSections.powSections L n` onto `Γ(L ^⊗ n, ⊤)` would be needed first.
Only the direction Stacks Tag 01VU uses is proved.

## References

* [Stacks Project, Tag 01PT](https://stacks.math.columbia.edu/tag/01PT)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe u

namespace DCAG.RelativeVeryAmple

/-! ### The tensor product of `𝒪_X`-modules, with no monoidal instance -/

/-- The tensor product of two `𝒪_X`-modules, at the spelling
`DCAG.Ample.tensorPowModuleAddIso` is stated in. Deliberately an `abbrev`: it has to unify both
with that spelling and with `(DCAG.RingedSpace.tensorSheaf X.toRingedSpace).obj (A, B)`, which is
where its functoriality comes from. -/
abbrev tensorModules (X : Scheme.{u}) (A B : X.Modules) : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).obj (A)).obj (B))

/-- **The tensor product of `𝒪_X`-modules is functorial in both arguments**, read off the two
legs of the bifunctor `DCAG.SheafOfModules.Tensor.sheafTensor`. -/
def tensorModulesMapIso (X : Scheme.{u}) {A A' B B' : X.Modules} (e : A ≅ A') (g : B ≅ B') :
    tensorModules X A B ≅ tensorModules X A' B' :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
        (X.presheaf) (forget₂ CommRingCat RingCat)
        ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).mapIso e).app B ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
        (X.presheaf) (forget₂ CommRingCat RingCat)
        ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).obj A').mapIso g

/-- **Stacks Tag 01CD for a morphism of schemes**, `f^* (A ⊗ B) ≅ f^* A ⊗ f^* B`. This is
`DCAG.PullbackTensorIso.pullbackTensorIso` at the pair `(A, B)`; the ringed-space spelling it is
stated in and the scheme spelling used here are the same objects. -/
def pullbackTensorModulesIso {X S : Scheme.{u}} (f : X ⟶ S) (A B : S.Modules) :
    (modulePullback f.toLRSHom.toShHom).obj (tensorModules S A B) ≅
      tensorModules X ((modulePullback f.toLRSHom.toShHom).obj A)
        ((modulePullback f.toLRSHom.toShHom).obj B) :=
  (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).app (A, B)

/-! ### Reindexing, and the degrees the ampleness predicate can see -/

/-- Reindexing of the tensor powers along an equality of exponents. -/
def tensorPowModuleCongr (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L] {n m : ℤ}
    (h : n = m) : tensorPowModule X L n ≅ tensorPowModule X L m :=
  eqToIso (by rw [h])

/-- Ampleness transfers along isomorphisms `pow n ≅ pow' (m n)` with `m` preserving positivity. -/
private theorem isAmpleForPowers_of_iso_comp {X : Scheme.{u}} {pow pow' : ℤ → X.Modules}
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ n → 1 ≤ m n) (e : ∀ n : ℕ, pow (n : ℤ) ≅ pow' (m n : ℤ)) :
    IsAmpleForPowers X pow → IsAmpleForPowers X pow' := by
  rintro ⟨hc, h⟩
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨n, hn, s, U, hU, hxU, hUaff⟩ := h x
  exact ⟨m n, hm n hn, (e n).hom.app ⊤ s, U, hU.trans (nonvanishingLocus_congr (e n) s).symm,
    hxU, hUaff⟩

/-- **Ampleness only looks at the nonnegative degrees of its family of powers.** A degreewise
isomorphism in the degrees `(n : ℤ)` for `n : ℕ` already transfers `DCAG.Ample.IsAmpleForPowers`,
because those are the only degrees at which the predicate evaluates its argument. Compare
`DCAG.Ample.isAmpleForPowers_congr`, which asks for an isomorphism in every integer degree. -/
theorem isAmpleForPowers_congr_nat {X : Scheme.{u}} {pow pow' : ℤ → X.Modules}
    (e : ∀ n : ℕ, pow (n : ℤ) ≅ pow' (n : ℤ)) :
    IsAmpleForPowers X pow ↔ IsAmpleForPowers X pow' :=
  ⟨isAmpleForPowers_of_iso_comp id (fun _ => id) e,
    isAmpleForPowers_of_iso_comp id (fun _ => id) fun n => (e n).symm⟩

/-! ### The three isomorphisms of tensor powers -/

/-- **Isomorphic invertible modules have isomorphic tensor powers**, in every nonnegative degree.
By induction on the degree: the degree-zero powers are both `𝒪_X`, and the step splits
`N ^⊗ (n + 1)` as `N ^⊗ n ⊗ N ^⊗ 1` with `DCAG.Ample.tensorPowModuleAddIso` and applies the given
isomorphism to each factor. -/
def tensorPowModuleIsoOfIso (X : Scheme.{u}) (N N' : X.Modules) [IsInvertibleModule X N]
    [IsInvertibleModule X N'] (e : N ≅ N') :
    (n : ℕ) → tensorPowModule X N (n : ℤ) ≅ tensorPowModule X N' (n : ℤ)
  | 0 => tensorPowModuleZeroIso X N ≪≫ (tensorPowModuleZeroIso X N').symm
  | (n + 1) =>
      tensorPowModuleCongr X N (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring) ≪≫
        (tensorPowModuleAddIso X N (n : ℤ) 1).symm ≪≫
        tensorModulesMapIso X (tensorPowModuleIsoOfIso X N N' e n)
          (tensorPowModuleOneIso X N ≪≫ e ≪≫ (tensorPowModuleOneIso X N').symm) ≪≫
        tensorPowModuleAddIso X N' (n : ℤ) 1 ≪≫
        tensorPowModuleCongr X N' (show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring)

/-- **`(L ^⊗ d) ^⊗ n ≅ L ^⊗ (d n)`**, for a nonnegative outer exponent and an arbitrary integer
inner one. By induction on `n`: the step splits the outer power as `(L ^⊗ d) ^⊗ n ⊗ (L ^⊗ d) ^⊗ 1`,
rewrites the first factor by the inductive hypothesis and the second as `L ^⊗ d`, and closes with
the addition law `L ^⊗ (d n) ⊗ L ^⊗ d ≅ L ^⊗ (d n + d)`. -/
def tensorPowModulePowIso (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L] (d : ℤ) :
    (n : ℕ) →
      tensorPowModule X (tensorPowModule X L d) (n : ℤ) ≅ tensorPowModule X L (d * (n : ℤ))
  | 0 =>
      tensorPowModuleZeroIso X (tensorPowModule X L d) ≪≫
        (tensorPowModuleZeroIso X L).symm ≪≫
        tensorPowModuleCongr X L (show (0 : ℤ) = d * ((0 : ℕ) : ℤ) by push_cast; ring)
  | (n + 1) =>
      tensorPowModuleCongr X (tensorPowModule X L d)
          (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring) ≪≫
        (tensorPowModuleAddIso X (tensorPowModule X L d) (n : ℤ) 1).symm ≪≫
        tensorModulesMapIso X (tensorPowModulePowIso X L d n)
          (tensorPowModuleOneIso X (tensorPowModule X L d)) ≪≫
        tensorPowModuleAddIso X L (d * (n : ℤ)) d ≪≫
        tensorPowModuleCongr X L
          (show d * (n : ℤ) + d = d * ((n + 1 : ℕ) : ℤ) by push_cast; ring)

/-- **Pullback commutes with the tensor powers of an invertible module**, in every nonnegative
degree: `f^* (M ^⊗ n) ≅ (f^* M) ^⊗ n`. The degree-zero case is
`DCAG.RelativeAmple.pullbackUnitModuleIso`, `f^* 𝒪_S ≅ 𝒪_X`, and the step is Stacks Tag 01CD.
Invertibility of `f^* M` is Stacks Tag 0B8L, an instance, so it is never written down. -/
def pullbackTensorPowModuleIso {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [IsInvertibleModule S M] :
    (n : ℕ) →
      (modulePullback f.toLRSHom.toShHom).obj (tensorPowModule S M (n : ℤ)) ≅
        tensorPowModule X ((modulePullback f.toLRSHom.toShHom).obj M) (n : ℤ)
  | 0 =>
      (modulePullback f.toLRSHom.toShHom).mapIso (tensorPowModuleZeroIso S M) ≪≫
        DCAG.RelativeAmple.pullbackUnitModuleIso f ≪≫
        (tensorPowModuleZeroIso X ((modulePullback f.toLRSHom.toShHom).obj M)).symm
  | (n + 1) =>
      (modulePullback f.toLRSHom.toShHom).mapIso
          (tensorPowModuleCongr S M (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring) ≪≫
            (tensorPowModuleAddIso S M (n : ℤ) 1).symm) ≪≫
        pullbackTensorModulesIso f (tensorPowModule S M (n : ℤ)) (tensorPowModule S M 1) ≪≫
        tensorModulesMapIso X (pullbackTensorPowModuleIso f M n)
          ((modulePullback f.toLRSHom.toShHom).mapIso (tensorPowModuleOneIso S M) ≪≫
            (tensorPowModuleOneIso X ((modulePullback f.toLRSHom.toShHom).obj M)).symm) ≪≫
        tensorPowModuleAddIso X ((modulePullback f.toLRSHom.toShHom).obj M) (n : ℤ) 1 ≪≫
        tensorPowModuleCongr X ((modulePullback f.toLRSHom.toShHom).obj M)
          (show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring)

/-! ### The two constructions of the tensor powers agree -/

/-- The Tag 01CS class that Tag 01CU's own tensor powers ask for, obtained from the one the
ampleness theory uses by the bridge
`DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible`. -/
theorem stacksIsInvertible (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L :=
  (DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ L).mpr ‹_›

/-- Tensoring on the right by an invertible `𝒪_X`-module is an equivalence, which is the
hypothesis `DCAG.SheafOfModules.TensorPower.tensorPower` is stated with. This is
`DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor` with its Tag 01CS hypothesis
supplied by `DCAG.RelativeVeryAmple.stacksIsInvertible`. -/
theorem isEquivalence_tensorRightFunctor_of_isInvertibleModule (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).flip.obj
        (L))).IsEquivalence := by
  let _ := stacksIsInvertible X L
  exact DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L

/-! ### Ampleness is an invariant of the isomorphism class -/

/-- **Ampleness depends only on the isomorphism class of the invertible module.** The module
documentation of `library/SchemeTheory/MorphismsOfSchemes/RelativeAmple/Basic.lean` records this as
not
available; it follows from `DCAG.RelativeVeryAmple.tensorPowModuleIsoOfIso` and
`DCAG.RelativeVeryAmple.isAmpleForPowers_congr_nat`. -/
theorem isAmple_congr {X : Scheme.{u}} (N N' : X.Modules) [hN : IsInvertibleModule X N]
    [hN' : IsInvertibleModule X N'] (e : N ≅ N') : IsAmple X N ↔ IsAmple X N' :=
  isAmpleForPowers_congr_nat (tensorPowModuleIsoOfIso X N N' e)

/-! ### Half of Stacks Tag 01PT -/

/-- **Half of Stacks Tag 01PT.** If a positive tensor power of an invertible module is ample then
the module is ample. The section of `(L ^⊗ d) ^⊗ n` whose nonvanishing locus is the affine open
produced by ampleness of `L ^⊗ d` is carried by `DCAG.RelativeVeryAmple.tensorPowModulePowIso` to
a section of `L ^⊗ (d n)`, with `d n ≥ 1`, and `DCAG.Ample.nonvanishingLocus_congr` says the
nonvanishing locus does not move. -/
theorem isAmple_of_isAmple_tensorPowModule {X : Scheme.{u}} (L : X.Modules)
    [IsInvertibleModule X L] (d : ℕ) (hd : 1 ≤ d)
    (h : IsAmple X (tensorPowModule X L (d : ℤ))) : IsAmple X L := by
  refine isAmpleForPowers_of_iso_comp (fun n => d * n)
    (fun n hn => Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    (fun n => tensorPowModulePowIso X L (d : ℤ) n ≪≫
      tensorPowModuleCongr X L (show (d : ℤ) * (n : ℤ) = ((d * n : ℕ) : ℤ) by push_cast; ring))
    h

/-- **Half of Stacks Tag 01PT, relative to a morphism.** If a positive tensor power of an
invertible module is ample relative to `f` then the module is ample relative to `f`. This is the
implication (2) ⟹ (1) of Stacks Tag 01VU once Tag 01VN has supplied relative ampleness of the very
ample power.

On the preimage of an affine open `V` of the base the hypothesis gives ampleness of
`(f⁻¹V).ι^* (L ^⊗ d)`, which `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso` identifies with
the `d`-th tensor power of `(f⁻¹V).ι^* L`; the absolute statement then applies on that
subscheme. -/
@[ega "II 4.6.9" "Clause (i)"]
theorem isRelativelyAmple_of_isRelativelyAmple_tensorPowModule {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] (d : ℕ) (hd : 1 ≤ d)
    (h : DCAG.RelativeAmple.IsRelativelyAmple f (tensorPowModule X L (d : ℤ))) :
    DCAG.RelativeAmple.IsRelativelyAmple f L := by
  refine ⟨h.1, fun V hV => isAmple_of_isAmple_tensorPowModule _ d hd ?_⟩
  exact (isAmple_congr _ _ (hN' := isInvertibleModule_tensorPowModule _ _ (d : ℤ))
    (pullbackTensorPowModuleIso (f ⁻¹ᵁ V).ι L d)).mp (h.2 V hV)

end DCAG.RelativeVeryAmple

end
