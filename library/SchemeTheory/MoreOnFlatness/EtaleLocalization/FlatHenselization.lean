/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/EtaleLocalization/FlatHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.BaseChangeAlongFlatAlgebra
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
public import SchemeTheory.ProEtaleCohomology.Morphisms.WeaklyEtale.IndEtale

/-!
# Flatness over a henselization

Let $R$ be a local ring and let $R^{sh}$ be its henselization with respect to an extension of the
residue field. An $R^{sh}$-module is flat over $R$ if and only if it is flat over the henselization
$R^h$ and if and only if it is flat over $R^{sh}$.

## Main results

* `flat_tfae_henselization`: the statement above
* `Module.Flat.of_isHenselization`: a module over a henselization that is flat over $R$ is flat over
  the henselization

## References

* [Stacks Project, Tag 05VL](https://stacks.math.columbia.edu/tag/05VL)
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x y

/-- A module over a henselization of a local ring `R` that is flat over `R` is flat over the
henselization. -/
theorem Module.Flat.of_isHenselization {R : Type u} [CommRing R] [IsLocalRing R]
    {Rh : Type v} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    (L : Type w) [Field L] [Algebra (ResidueField R) L] [IsHenselization R L Rh]
    (M : Type x) [AddCommGroup M] [Module R M] [Module Rh M] [IsScalarTower R Rh M]
    [Module.Flat R M] : Module.Flat Rh M :=
  have : Algebra.WeaklyEtale R Rh :=
    Algebra.weaklyEtale_of_ind_etale (IsHenselization.ind_etale (R := R) (L := L) (Rh := Rh))
  Module.Flat.of_flat_of_mulFlat R Rh (Algebra.WeaklyEtale.flat_lmul' R Rh) M inferInstance

/-- A module over a henselization of a local ring `R` is flat over `R` if and only if it is flat
over the henselization. -/
private theorem flat_iff_of_isHenselization {R : Type u} [CommRing R] [IsLocalRing R]
    {Rh : Type v} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    (L : Type w) [Field L] [Algebra (ResidueField R) L] [IsHenselization R L Rh]
    (M : Type x) [AddCommGroup M] [Module R M] [Module Rh M] [IsScalarTower R Rh M] :
    Module.Flat R M ↔ Module.Flat Rh M :=
  have : Module.Flat R Rh := IsHenselization.flat (L := L)
  ⟨fun _ => Module.Flat.of_isHenselization (R := R) (Rh := Rh) L M,
    fun _ => Module.Flat.trans R Rh M⟩

/-- For a tower `A → B → C`, the restrictions of scalars of a `C`-module to `A` and `B` are a scalar
tower. -/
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

/-- Let `Rh` be the henselization of a local ring `R` and let `Rsh` be a henselization with respect
to an extension `K` of the residue field. For an `Rsh`-module, flatness over `R`, over `Rh` and over
`Rsh` are equivalent. -/
@[stacks 05VL "conditions (1)--(3)",
  sga "4 VIII 4.1" "more general",
  sga "4 VIII 4.4" "more general"]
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
