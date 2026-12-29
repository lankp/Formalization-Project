/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/GlobalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.CommutativeAlgebra.GlobalDimension.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor dimension over a ring of bounded global dimension

Let `R` be a commutative ring of global dimension at most `d`. Then every `R`-module has Tor
dimension at most `d`, a complex whose cohomology is concentrated in `[a, b]` has Tor amplitude
in `[a - d, b]`, and a complex has finite Tor dimension exactly when it lies in the bounded
derived category.

## Implementation notes

Tor amplitude is `DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude`, which computes `K ⊗_R^L
  M` as `K ⊗ P` for the
chosen projective resolution `P` of `M`; global dimension is `ringGlobalDimension`. Membership
in the bounded derived category is the bounded-object property of the canonical `t`-structure on
`D(R)` applied to the image of the complex under the localisation functor.

Because `DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude` evaluates `K ⊗ P` at the *chosen*
  projective resolution `P`
of `M`, the amplitude bound of part (2) is obtained by moving both tensor factors, never by
computing a derived tensor product: the first factor `K` is replaced by a bounded above complex
of projectives and then by its canonical truncation, and the second factor by a projective
resolution of `M` of length `d`, which exists because global dimension at most `d` bounds the
projective dimension of `M`. Each replacement is a quasi-isomorphism between K-flat complexes, so
it is inverted after tensoring (`quasiIso_tensorRight_map`, `quasiIso_tensorLeft_map`), and the
resulting complex is a tensor product of a complex concentrated in `[a, b]` with one concentrated
in `[-d, 0]`, hence vanishes degreewise outside `[a - d, b]`.

## References

* [Stacks Project, Tag 066P](https://stacks.math.columbia.edu/tag/066P)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace DCAG.TorAmplitude

universe u v

attribute [local instance] HasDerivedCategory.standard

@[expose] public section

/-- Tensoring on the left with a fixed complex preserves homotopy equivalences. -/
public noncomputable def tensorLeftHomotopyEquiv
    {R : Type u} [CommRing R] (L : CochainComplex (ModuleCat.{u} R) ℤ)
    {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (h : HomotopyEquiv P Q) :
    HomotopyEquiv ((tensorLeft L).obj P) ((tensorLeft L).obj Q) where
  hom := (tensorLeft L).map h.hom
  inv := (tensorLeft L).map h.inv
  homotopyHomInvId := by
    rw [← (tensorLeft L).map_comp, ← (tensorLeft L).map_id]
    exact HomologicalComplex.mapBifunctorMapHomotopy₂
      (K₁ := L) (L₁ := L) (K₂ := P) (L₂ := P) (f₁ := 𝟙 L) h.homotopyHomInvId
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
  homotopyInvHomId := by
    rw [← (tensorLeft L).map_comp, ← (tensorLeft L).map_id]
    exact HomologicalComplex.mapBifunctorMapHomotopy₂
      (K₁ := L) (L₁ := L) (K₂ := Q) (L₂ := Q) (f₁ := 𝟙 L) h.homotopyInvHomId
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)

/-- Over a ring of global dimension at most `d`, every module has projective dimension at
most `d`. -/
public theorem hasProjectiveDimensionLE_of_globalDimension_le (R : Type u) [CommRing R] (d : ℕ)
    (hR : ringGlobalDimension R ≤ d) (M : ModuleCat.{u} R) :
    HasProjectiveDimensionLE M d := by
  rw [← projectiveDimension_le_iff]
  exact (le_iSup (fun N : ModuleCat.{u} R ↦ projectiveDimension N) M).trans hR

/-- Derived tensoring with the unit module `R` recovers the cohomology of the complex. -/
public noncomputable def derivedTensorHomologyUnitIso (R : Type u) [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology K (ModuleCat.of R R) i ≅
      K.homology i := by
  let P := ProjectiveResolution.of (ModuleCat.of R R)
  let Q := ProjectiveResolution.self (ModuleCat.of R R)
  let e := ProjectiveResolution.homotopyEquiv P Q
  let ee := FaithfullyFlat.homotopyEquivExtendDownNat e
  let te := tensorLeftHomotopyEquiv K ee
  let eu : Q.complex.extend ComplexShape.embeddingDownNat ≅
      HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ) :=
    HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat (ModuleCat.of R R) 0 0 rfl
  exact (te.toHomologyIso i).trans
    (((HomologicalComplex.homologyFunctor _ _ i).mapIso ((tensorLeft K).mapIso eu)).trans
      ((HomologicalComplex.homologyFunctor _ _ i).mapIso
        (HomologicalComplex.rightUnitor K)))

end

end DCAG.TorAmplitude
