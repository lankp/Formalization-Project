/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/EtaleLocalization/FlatHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ProEtaleCohomology.Morphisms.WeaklyEtale.IndEtale
public import Preliminaries.CommutativeAlgebra.Flat.BaseChangeAlongFlatAlgebra
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat

/-!
# Flatness over a henselization

## Main results

* `Module.Flat.of_isHenselization`: a module over a henselization of a local ring `R` is flat over
  the henselization if it is flat over `R`.
* `flat_tfae_henselization`: for a module over a henselization `Rsh` of `R` with larger residue
  field, flatness over `R`, over the henselization `Rh` and over `Rsh` are equivalent.

## References

* [Stacks Project, Tag 05VL](https://stacks.math.columbia.edu/tag/05VL)
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x y

/-- **Flatness ascends to a henselization.** A module over a henselization `Rh` of a local ring
`R` whose restriction to `R` is flat is flat over `Rh`. A henselization is ind-étale, hence
weakly étale (Stacks 097N), and flatness over the base ascends along a weakly étale ring map
(Stacks 092C). -/
theorem Module.Flat.of_isHenselization {R : Type u} [CommRing R] [IsLocalRing R]
    {Rh : Type v} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    (L : Type w) [Field L] [Algebra (ResidueField R) L] [IsHenselization R L Rh]
    (M : Type x) [AddCommGroup M] [Module R M] [Module Rh M] [IsScalarTower R Rh M]
    [Module.Flat R M] : Module.Flat Rh M :=
  have : Algebra.WeaklyEtale R Rh :=
    Algebra.weaklyEtale_of_ind_etale (IsHenselization.ind_etale (R := R) (L := L) (Rh := Rh))
  flat_of_flat_of_mul_flat R Rh (Algebra.WeaklyEtale.flat_lmul' R Rh) M inferInstance

/-- A module over a henselization is flat over the local ring if and only if it is flat over the
henselization. -/
private theorem flat_iff_of_isHenselization {R : Type u} [CommRing R] [IsLocalRing R]
    {Rh : Type v} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    (L : Type w) [Field L] [Algebra (ResidueField R) L] [IsHenselization R L Rh]
    (M : Type x) [AddCommGroup M] [Module R M] [Module Rh M] [IsScalarTower R Rh M] :
    Module.Flat R M ↔ Module.Flat Rh M :=
  have : Module.Flat R Rh := IsHenselization.flat (L := L)
  ⟨fun _ => Module.Flat.of_isHenselization (R := R) (Rh := Rh) L M,
    fun _ => Module.Flat.trans R Rh M⟩

/-- For a tower `A → B → C` of commutative rings and a `C`-module `N`, the `A`- and `B`-module
structures obtained by restricting along the structure maps to `C` make `N` a scalar tower. -/
private theorem isScalarTower_compHom_algebraMap {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (N : Type*) [AddCommGroup N] [Module C N] :
    letI : Module B N := Module.compHom N (algebraMap B C)
    letI : Module A N := Module.compHom N (algebraMap A C)
    IsScalarTower A B N := by
  let : Module B N := Module.compHom N (algebraMap B C)
  let : Module A N := Module.compHom N (algebraMap A C)
  refine ⟨fun r s n => ?_⟩
  change algebraMap B C (r • s) • n = algebraMap A C r • (algebraMap B C s • n)
  simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B C, mul_smul]

variable {R : Type u} {Rh : Type v} {Rsh : Type w} [CommRing R] [IsLocalRing R]
  [CommRing Rh] [IsLocalRing Rh] [CommRing Rsh] [IsLocalRing Rsh]
  [Algebra R Rh] [Algebra Rh Rsh] [Algebra R Rsh] [IsScalarTower R Rh Rsh]
  [IsHenselization R (ResidueField R) Rh]
  {K : Type x} [Field K] [Algebra (ResidueField R) K]
  [IsHenselization R K Rsh]

include K

/-- **Stacks Project, Tag 05VL, conditions (1)--(3).** A module over a henselization with
extended residue field is flat over the original local ring if and only if it is flat over the
henselization with unchanged residue field, if and only if it is flat over the
extended-residue-field henselization. A strict henselization is the case where `K` is a separable
closure of the residue field. -/
@[stacks 05VL "conditions (1)--(3)",
  sga "4 VIII 4.1" "more general",
  sga "4 VIII 4.4" "more general",
  sga "4 XVII 5.5.29" "Flatness clause"]
theorem flat_tfae_henselization {Msh : Type y} [AddCommGroup Msh] [Module Rsh Msh] :
    letI : Module Rh Msh := Module.compHom Msh (algebraMap Rh Rsh)
    letI : Module R Msh := Module.compHom Msh (algebraMap R Rsh)
    List.TFAE [Module.Flat R Msh, Module.Flat Rh Msh, Module.Flat Rsh Msh] := by
  let : Module Rh Msh := Module.compHom Msh (algebraMap Rh Rsh)
  let : Module R Msh := Module.compHom Msh (algebraMap R Rsh)
  let : IsScalarTower R Rh Msh := isScalarTower_compHom_algebraMap Msh
  let : IsScalarTower R Rsh Msh := IsScalarTower.of_compHom R Rsh Msh
  let : Module.Flat R Rh := IsHenselization.flat (L := ResidueField R)
  let : Module.Flat R Rsh := IsHenselization.flat (L := K)
  tfae_have 1 ↔ 2 := flat_iff_of_isHenselization (Rh := Rh) (ResidueField R) Msh
  tfae_have 1 ↔ 3 := flat_iff_of_isHenselization (Rh := Rsh) K Msh
  tfae_finish

end

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x y

end
