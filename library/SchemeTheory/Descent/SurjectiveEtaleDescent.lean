/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SurjectiveEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Etale.Descent
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Permanence

/-!
# Descent along a surjective étale morphism of sources

Let $X \to Y \to Z$ be morphisms of schemes with $X \to Y$ surjective and étale. If the composite is
étale, or locally of finite type, or locally of finite type and locally quasi-finite, then so is
$Y \to Z$.

## Main results

* `DCAG.Etale.etale_of_comp_surjective_etale`: the statement for étale morphisms.
* `AlgebraicGeometry.locallyOfFiniteType_of_comp_surjective_etale`: the statement for morphisms
  locally of finite type.
* `AlgebraicGeometry.locallyQuasiFinite_of_comp_surjective_etale`: the statement for morphisms
  locally of finite type and locally quasi-finite.

## References

* [Stacks Project, Tag 02K6](https://stacks.math.columbia.edu/tag/02K6)
* [Stacks Project, Tag 02KL](https://stacks.math.columbia.edu/tag/02KL)
* [Stacks Project, Tag 02KM](https://stacks.math.columbia.edu/tag/02KM)
* [Stacks Project, Tag 0GWS](https://stacks.math.columbia.edu/tag/0GWS)
-/

@[expose] public section

open CategoryTheory

universe u

namespace DCAG.Etale

open AlgebraicGeometry

/-- Let `f : X ⟶ Y` be surjective and étale. If `f ≫ q` is étale, then so is `q`. See also
[EGA, IV 17.7.5]. -/
@[stacks 02KM "etale_case"]
theorem etale_of_comp_surjective_etale {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (q : Y ⟶ S) [Surjective f] [Etale f] [Etale (f ≫ q)] :
    Etale q :=
  have : LocallyOfFinitePresentation q := locallyOfFinitePresentation_of_comp_of_fppf f q
  etale_of_comp_surjective_etale_of_locallyOfFinitePresentation f q

end DCAG.Etale

namespace AlgebraicGeometry

/-- Let `α` be surjective and étale. If `α ≫ k` is locally of finite type, then so is `k`. -/
theorem locallyOfFiniteType_of_comp_surjective_etale {T₁ T₂ T₃ : Scheme.{u}}
    (α : T₁ ⟶ T₂) (k : T₂ ⟶ T₃) (hs : Surjective α) (het : Etale α)
    (hαk : LocallyOfFiniteType (α ≫ k)) :
    LocallyOfFiniteType k :=
  have : Surjective α := hs
  have : Etale α := het
  have : LocallyOfFiniteType (α ≫ k) := hαk
  locallyOfFiniteType_of_comp_of_fppf α k

/-- Let `α` be surjective and étale. If `α ≫ k` is locally of finite type and locally quasi-finite,
then so is `k`. -/
theorem locallyQuasiFinite_of_comp_surjective_etale {T₁ T₂ T₃ : Scheme.{u}}
    (α : T₁ ⟶ T₂) (k : T₂ ⟶ T₃) (hs : Surjective α) (het : Etale α)
    (hαk : ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) (α ≫ k)) :
    ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) k :=
  have hft : LocallyOfFiniteType k := locallyOfFiniteType_of_comp_surjective_etale α k hs het hαk.1
  have : Surjective α := hs
  have : LocallyQuasiFinite (α ≫ k) := hαk.2
  ⟨hft, locallyQuasiFinite_of_comp_surjective α k⟩

end AlgebraicGeometry
