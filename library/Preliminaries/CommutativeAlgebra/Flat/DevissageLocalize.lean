/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageLocalize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.DevissageBaseChange

/-!
# Localizing a complete dévissage at the base prime

Given a complete dévissage `D` of `N/S/R` over a prime `r` of `R` (`Module.CompleteDevissage`),
localizing every ring and every module of `D` at the image of `r.primeCompl` gives a complete
dévissage over the local ring `R_r = Localization r.primeCompl` and the ideal `rR_r`. Its
stage algebras are `Localization (Algebra.algebraMapSubmonoid (D.A i) r.primeCompl)` and its stage
modules are `LocalizedModule (Algebra.algebraMapSubmonoid (D.A i) r.primeCompl) (D.M i)`.

## Main results

* `DCAG.Flatness.isPrime_map_algebraMap_primeCompl`: the prime `r` stays prime in `R_r`.
* `DCAG.Flatness.finiteType_of_isLocalization` and
  `DCAG.Flatness.finiteType_localization_algebraMapSubmonoid`: `S_r` is of finite type over
  `R_r` when `S` is of finite type over `R`.

## References

* [Stacks Project, Tag 05HX](https://stacks.math.columbia.edu/tag/05HX)
-/

@[expose] public section

open AlgebraicGeometry

universe u v w

namespace DCAG.Flatness

/-- A prime `r` of `R` generates a prime ideal in a localization `R'` of `R` at `r.primeCompl`. -/
public instance isPrime_map_algebraMap_primeCompl {R : Type*} [CommRing R] {r : Ideal R}
    [r.IsPrime] (R' : Type*) [CommRing R'] [Algebra R R'] [IsLocalization r.primeCompl R'] :
    (Ideal.map (algebraMap R R') r).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint r.primeCompl R' r ‹_›
    (Set.disjoint_left.mpr fun _ hx hx' => hx hx')

/-- If `S` is of finite type over `R`, `Rₚ` is a localization of `R` at `P` and `Sₚ` is a
localization of `S` at the image of `P`, compatibly with the algebra maps, then `Sₚ` is of finite
type over `Rₚ`. The four rings lie in one universe. -/
public theorem finiteType_of_isLocalization {R S Rₚ Sₚ : Type u} [CommRing R] [CommRing S]
    [CommRing Rₚ] [CommRing Sₚ] [Algebra R S] [Algebra R Rₚ] [Algebra R Sₚ] [Algebra S Sₚ]
    [Algebra Rₚ Sₚ] [IsScalarTower R S Sₚ] [IsScalarTower R Rₚ Sₚ] (P : Submonoid R)
    [IsLocalization P Rₚ] [IsLocalization (Algebra.algebraMapSubmonoid S P) Sₚ]
    [Algebra.FiniteType R S] : Algebra.FiniteType Rₚ Sₚ :=
  RingHom.finiteType_algebraMap.mp
    (RingHom.finiteType_isStableUnderBaseChange.of_isLocalization P
      (RingHom.finiteType_algebraMap.mpr ‹_›))

/-- The canonical localization of an algebra of finite type is of finite type over the
localization of the base. -/
public instance finiteType_localization_algebraMapSubmonoid {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (P : Submonoid R) :
    Algebra.FiniteType (Localization P) (Localization (Algebra.algebraMapSubmonoid S P)) :=
  finiteType_of_isLocalization (S := S) P

end DCAG.Flatness

namespace Module.CompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N] {r : Ideal R}
  [r.IsPrime] (D : CompleteDevissage R S N r)

/-! ### Restriction of scalars along the maps of a dévissage -/

/-- The lower algebra at a stage acts on the stage module through `toLeft`. -/
public instance moduleBM (i : Fin (D.stepCount + 1)) : Module (D.B i) (D.M i) :=
  Module.compHom (D.M i) (D.toLeft i).toRingHom

/-- The upper algebra at a stage is an algebra over the lower one through `toLeft`. -/
public instance algebraBA (i : Fin (D.stepCount + 1)) : Algebra (D.B i) (D.A i) :=
  (D.toLeft i).toRingHom.toAlgebra

/-- The scalar tower `R → D.B i → D.A i`. -/
public instance isScalarTowerRBA (i : Fin (D.stepCount + 1)) :
    IsScalarTower R (D.B i) (D.A i) :=
  IsScalarTower.of_algebraMap_eq fun x => ((D.toLeft i).commutes x).symm

/-- The scalar tower `D.B i → D.A i → D.M i`. -/
public instance isScalarTowerBAM (i : Fin (D.stepCount + 1)) :
    IsScalarTower (D.B i) (D.A i) (D.M i) :=
  ⟨fun b a m => by change (D.toLeft i b * a) • m = D.toLeft i b • (a • m); rw [mul_smul]⟩

/-- The upper algebra at a stage is finite over the lower one. -/
public instance finiteBA (i : Fin (D.stepCount + 1)) : Module.Finite (D.B i) (D.A i) :=
  RingHom.finite_algebraMap.mp (D.left_finite i)

/-- The module at a stage is finite over the lower algebra. -/
public instance finiteBM (i : Fin (D.stepCount + 1)) : Module.Finite (D.B i) (D.M i) :=
  Module.Finite.trans (D.A i) (D.M i)

/-- The original algebra acts on the first stage module through `toA₀`. -/
public instance moduleSM₀ : Module S (D.M 0) := Module.compHom (D.M 0) D.toA₀.toRingHom

/-- The first upper algebra is an algebra over the original algebra through `toA₀`. -/
public instance algebraSA₀ : Algebra S (D.A 0) := D.toA₀.toRingHom.toAlgebra

/-- The scalar tower `R → S → D.A 0`. -/
public instance isScalarTowerRSA₀ : IsScalarTower R S (D.A 0) :=
  IsScalarTower.of_algebraMap_eq fun x => (D.toA₀.commutes x).symm

/-- The scalar tower `S → D.A 0 → D.M 0`. -/
public instance isScalarTowerSA₀M₀ : IsScalarTower S (D.A 0) (D.M 0) :=
  ⟨fun b a m => by change (D.toA₀ b * a) • m = D.toA₀ b • (a • m); rw [mul_smul]⟩

/-- A lower algebra acts on the next stage's module through `toRight`. -/
public instance moduleBMsucc (i : Fin D.stepCount) : Module (D.B i.castSucc) (D.M i.succ) :=
  Module.compHom (D.M i.succ) (D.toRight i).toRingHom

/-- The next stage's upper algebra is an algebra over a lower algebra through `toRight`. -/
public instance algebraBAsucc (i : Fin D.stepCount) :
    Algebra (D.B i.castSucc) (D.A i.succ) := (D.toRight i).toRingHom.toAlgebra

/-- The scalar tower `R → D.B i.castSucc → D.A i.succ`. -/
public instance isScalarTowerRBAsucc (i : Fin D.stepCount) :
    IsScalarTower R (D.B i.castSucc) (D.A i.succ) :=
  IsScalarTower.of_algebraMap_eq fun x => ((D.toRight i).commutes x).symm

/-- The scalar tower `D.B i.castSucc → D.A i.succ → D.M i.succ`. -/
public instance isScalarTowerBAMsucc (i : Fin D.stepCount) :
    IsScalarTower (D.B i.castSucc) (D.A i.succ) (D.M i.succ) :=
  ⟨fun b a m => by
    change (D.toRight i b * a) • m = D.toRight i b • (a • m); rw [mul_smul]⟩

end Module.CompleteDevissage

end
