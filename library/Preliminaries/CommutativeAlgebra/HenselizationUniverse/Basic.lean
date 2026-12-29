/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HenselizationUniverse/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The henselization with the base and the henselization in independent universes

`IsLocalRing.IsHenselization R L Rh` already binds the universes of `R`, `L` and `Rh`
independently: its `ind_etale` field speaks about `ULift.{u} Rh`, which is
`DCAG.IndEtale R Rh`. Its two universal properties, however, are proved for `R` and `Rh`
in one universe — `HenselianLocalRing.indEtaleAlgHom` (Lemma 04GS) and
`HenselianLocalRing.indEtaleAlgHomOfResidue` (Lemma 04GU) both take
`{R Rh : Type u}`. This file restates them at independent universes, proving each from the
single-universe form by lifting the base and the algebra into a common universe with `ULift`.

## Main results

* `DCAG.existsUnique_isLocalHom_comp_residue_of_indEtale`: Lemma 04GU likewise.
* `DCAG.isHenselization_of_indEtale_of_surjective`,
  `DCAG.exists_isHenselization_of_indEtale`: recognising a henselization from
  ind-étaleness, at independent universes.

## Implementation notes

Nothing in `StacksFrontier/RingTheory/Henselian/` is modified: the generalisations are obtained from
its public API. The lifting step is always the same — replace `R : Type u` by `ULift.{v} R` and
`Rh : Type v` by `ULift.{u} Rh`, both of which live in `Type (max u v)`, transport the ind-étale
hypothesis with `DCAG.indEtale_of_equiv`, apply the single-universe lemma, and carry the
resulting algebra map back along `ULift.ringEquiv`. Residue fields are carried along by
`IsLocalRing.ResidueField.map` of `ULift.ringEquiv`, which is a local ring map because a ring
equivalence is.

## References

* [StacksProject 04GS](https://stacks.math.columbia.edu/tag/04GS)
* [StacksProject 04GU](https://stacks.math.columbia.edu/tag/04GU)
* [StacksProject 04GQ](https://stacks.math.columbia.edu/tag/04GQ)

## Tags

henselization, strict henselization, universal property, ind-étale, universe, ULift
-/

@[expose] public section

open IsLocalRing

universe u v w

namespace DCAG

/-- A henselization is ind-étale over its base, in the universe-independent sense. This is the
`ind_etale` field of `IsLocalRing.IsHenselization` read through `DCAG.IndEtale`. -/
theorem indEtale_of_isHenselization {R : Type u} [CommRing R] [IsLocalRing R]
    (L : Type v) [Field L] [Algebra (ResidueField R) L]
    {Rh : Type w} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh] [IsHenselization R L Rh] :
    IndEtale R Rh :=
  IsHenselization.ind_etale (R := R) (L := L) (Rh := Rh)

/-- **The universal property of the strict henselization at independent universes** (Lemma 04GU).
Let `A` be a local ring, let `B` be a local `A`-algebra which is ind-étale, and let `C` be a
henselian local ring. A ring map `φ : κ(B) → κ(C)` compatible with the two structure maps out of
`A` is induced by exactly one local `A`-algebra map `B → C`. The three rings have independent
universes. -/
@[ega "IV 18.6.6" "more general", ega "IV 18.8.8" "more general", sga "4 VIII 4.4" "more general"]
theorem existsUnique_isLocalHom_comp_residue_of_indEtale
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [IsLocalRing B] [HenselianLocalRing C]
    (hi : IndEtale A B) (φ : ResidueField B →+* ResidueField C)
    (hφ : φ.comp ((residue B).comp (algebraMap A B)) = (residue C).comp (algebraMap A C)) :
    ∃! f : B →ₐ[A] C, IsLocalHom f ∧
      (residue C).comp f.toRingHom = φ.comp (residue B) :=
  ⟨HenselianLocalRing.indEtaleAlgHomOfResidue hi φ hφ,
    ⟨HenselianLocalRing.isLocalHom_indEtaleAlgHomOfResidue hi φ hφ,
      HenselianLocalRing.comp_residue_indEtaleAlgHomOfResidue hi φ hφ⟩,
    fun g hg => HenselianLocalRing.indEtaleAlgHomOfResidue_unique hi φ hφ g hg.1 hg.2⟩

/-- The residue field maps of a tower `A → B → C` of local rings compose on residue classes. -/
private theorem map_map_residue_of_tower
    {A B C : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [CommRing C] [IsLocalRing C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)] (a : A) :
    ResidueField.map (algebraMap B C) (ResidueField.map (algebraMap A B) (residue A a)) =
      residue C (algebraMap A C a) := by
  simp [← IsScalarTower.algebraMap_apply A B C]

/-- **Recognising the henselization at an intermediate ring**, at independent universes. If `C` is
a henselization of `A` with residue field `L` and `C` is ind-étale over an intermediate local ring
`B`, with `A → B → C` local, then `C` is a henselization of `B` with residue field `L`; and if `L`
is a separable algebraic closure of `κ(A)` it is one of `κ(B)`. -/
theorem exists_isHenselization_of_indEtale
    {A B C L : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [CommRing C] [IsLocalRing C] [Field L] [Algebra (ResidueField A) L]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)]
    [IsHenselization A L C] (hi : IndEtale B C) :
    ∃ alg : Algebra (ResidueField B) L,
      letI := alg
      IsHenselization B L C ∧
        (IsSepClosure (ResidueField A) L → IsSepClosure (ResidueField B) L) := by
  obtain ⟨e, he⟩ := IsHenselization.exists_residueFieldEquiv (R := A) (L := L) (Rh := C)
  let φ := e.symm.toRingHom.comp (ResidueField.map (algebraMap B C))
  let := φ.toAlgebra
  refine ⟨φ.toAlgebra, ⟨IsHenselization.henselian (R := A) (L := L), hi, e, fun b => ?_⟩,
    fun hs => ?_⟩
  · change e (e.symm (ResidueField.map (algebraMap B C) (residue B b))) = _
    rw [e.apply_symm_apply, ResidueField.map_residue]
  · let := hs
    let : Algebra (ResidueField A) (ResidueField B) :=
      (ResidueField.map (algebraMap A B)).toAlgebra
    have : IsScalarTower (ResidueField A) (ResidueField B) L := by
      refine IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => ?_)
      obtain ⟨a, rfl⟩ := residue_surjective a
      apply e.injective
      change e (algebraMap (ResidueField A) L (residue A a)) =
        e (e.symm (ResidueField.map (algebraMap B C)
          (ResidueField.map (algebraMap A B) (residue A a))))
      rw [he, e.apply_symm_apply, map_map_residue_of_tower]
    exact ⟨IsSepClosure.sep_closed (ResidueField A),
      Algebra.isSeparable_tower_top_of_isSeparable (ResidueField A) (ResidueField B) L⟩

end DCAG

end
