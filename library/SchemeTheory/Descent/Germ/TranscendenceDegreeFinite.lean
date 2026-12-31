/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/TranscendenceDegreeFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.Descent.Germ.OfSchemeHom
public import SchemeTheory.Descent.Germ.TranscendenceDegree
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre

/-!
# Finite transcendence degree of the residue fields

## Main results

* `AlgebraicGeometry.MorphismOfGerms.exists_natCast_hasResidueFieldTranscendenceDegree`: the
  transcendence degree is finite for a morphism that is locally of finite type.

## References

* [Stacks Project, Tag 04NK](https://stacks.math.columbia.edu/tag/04NK)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.MorphismOfGerms

/-- If `g` is locally of finite type, then its morphism of germs at every point has a finite
transcendence degree of the residue fields. -/
theorem exists_natCast_hasResidueFieldTranscendenceDegree {U V : Scheme.{u}} (g : U ⟶ V)
    [LocallyOfFiniteType g] (u : U) :
    ∃ n : ℕ, HasResidueFieldTranscendenceDegree (n : ℕ∞) (ofSchemeHom g u) := by
  classical
  let gr : Representative (⟨U, u⟩ : GermOfScheme.{u}) ⟨V, g u⟩ :=
    { source := ⊤
      mem_source := by simp
      hom := U.topIso.hom ≫ g
      map_point := rfl }
  let xg : gr.source.toScheme := ⟨u, gr.mem_source⟩
  have : LocallyOfFiniteType gr.hom := inferInstanceAs (LocallyOfFiniteType (U.topIso.hom ≫ g))
  let _ : Algebra (V.residueField (g u)) (gr.source.toScheme.residueField xg) :=
    (gr.hom.residueFieldMap xg).hom.toAlgebra
  have : Algebra.EssFiniteType (V.residueField (g u)) (gr.source.toScheme.residueField xg) :=
    residueField_essFiniteType_of_locallyOfFiniteType gr.hom xg
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp
    (trdeg_lt_aleph0 (V.residueField (g u)) (gr.source.toScheme.residueField xg))
  exact ⟨n, gr, rfl, (congrArg Cardinal.toENat hn).trans (Cardinal.toENat_nat n)⟩

end AlgebraicGeometry.MorphismOfGerms
