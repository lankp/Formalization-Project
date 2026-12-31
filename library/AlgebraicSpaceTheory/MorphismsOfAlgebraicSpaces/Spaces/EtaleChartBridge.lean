/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite

/-!
# Base changes to schemes and étale charts

Let `P` be a property of morphisms of schemes that is preserved by composition with an étale
morphism on the source. If every represented base change of a morphism has `P`, then the morphism
has `P` on every étale chart.

## Main results

* `AlgebraicGeometry.Space.etale_of_comp_etale_chart`: a morphism of the site between two étale
  charts of a presheaf is étale.
* `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp`: the statement
  above.
* `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_locallyOfFiniteType`,
  `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_locallyQuasiFinite`: morphisms
  locally of finite type and locally quasi-finite morphisms.

## References

* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Cancellation between two étale charts -/

/-- Let `a : h_U ⟶ G` and `c : h_W ⟶ G` be étale charts of a presheaf. A morphism `l : U ⟶ W` of the
site over `G` is étale. -/
theorem etale_of_comp_etale_chart {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U W : BigFppfOver B S hS} {a : yoneda.obj U ⟶ G} {c : yoneda.obj W ⟶ G} {l : U ⟶ W}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hc : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (hl : yoneda.map l ≫ c = a) :
    Etale ((BigFppfOver.toScheme B S hS).map l) := by
  have hi : yoneda.map (𝟙 U) ≫ a = yoneda.map l ≫ c := by simp [hl]
  have hsecond : Etale ((BigFppfOver.toScheme B S hS).map (ha.rep.snd c)) := ha.property_snd c
  have hfirst : Etale ((BigFppfOver.toScheme B S hS).map (ha.rep.fst' c)) :=
    hc.property a (yoneda.map (ha.rep.snd c)) (ha.rep.fst' c) (ha.rep.isPullback' c).flip
  have hsection : Etale ((BigFppfOver.toScheme B S hS).map
      (ha.rep.lift' (g := c) (𝟙 U) l hi)) := by
    refine MorphismProperty.of_postcomp (@Etale.{u} : MorphismProperty Scheme.{u}) _
      ((BigFppfOver.toScheme B S hS).map (ha.rep.fst' c)) hfirst ?_
    rw [← Functor.map_comp, ha.rep.lift'_fst (g := c) (𝟙 U) l hi, CategoryTheory.Functor.map_id]
    infer_instance
  rw [← ha.rep.lift'_snd (g := c) (𝟙 U) l hi, Functor.map_comp]
  infer_instance

/-! ### A property of a representable morphism passes to the étale charts -/

/-- Let `P` be a property of morphisms of schemes such that `i ≫ p` has `P` if `i` is étale and `p`
has `P`. If every represented base change of a morphism of presheaves has `P`, then the morphism has
`P` on every étale chart, which is condition (1) of [Stacks, Tag 03MJ]. -/
@[stacks 03MJ "condition (1) from the represented base changes"]
theorem presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp (P : MorphismProperty Scheme.{u})
    (hP : ∀ {X Y Z : Scheme.{u}} (i : X ⟶ Y) (p : Y ⟶ Z), Etale i → P p → P (i ≫ p)) :
    PresheafImpliesHoldsOnEveryEtaleChart B S hS P := by
  intro G H φ hφ U V a b h ha hb hcomm
  have hc : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (hφ.rep.fst b) :=
    presheaf_of_isPullback B S hS (hφ.rep.isPullback b).flip hb
  have hi : a ≫ φ = yoneda.map h ≫ b := hcomm.symm
  have hl : Etale ((BigFppfOver.toScheme B S hS).map (hφ.rep.lift (g := b) a h hi)) :=
    etale_of_comp_etale_chart B S hS ha hc (hφ.rep.lift_fst (g := b) a h hi)
  rw [← hφ.rep.lift_snd (g := b) a h hi, Functor.map_comp]
  exact hP _ _ hl (hφ.property_snd b)

/-- Let `P` be a property of morphisms of schemes that is stable under composition and holds for
étale morphisms. If every represented base change of a morphism of presheaves has `P`, then the
morphism has `P` on every étale chart. -/
theorem presheafImpliesHoldsOnEveryEtaleChart_of_etale_le (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderComposition]
    (hle : (@Etale.{u} : MorphismProperty Scheme.{u}) ≤ P) :
    PresheafImpliesHoldsOnEveryEtaleChart B S hS P :=
  presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp B S hS P
    fun i p hi hp ↦ P.comp_mem i p (hle _ _ _ hi) hp

/-- If every represented base change of a morphism is locally of finite type, then the morphism is
locally of finite type on every étale chart. -/
theorem presheafImpliesHoldsOnEveryEtaleChart_locallyOfFiniteType :
    PresheafImpliesHoldsOnEveryEtaleChart B S hS
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) :=
  presheafImpliesHoldsOnEveryEtaleChart_of_etale_le B S hS _
    fun _ _ f (_ : Etale f) ↦ (inferInstance : LocallyOfFiniteType f)

/-- If every represented base change of a morphism is locally of finite type and locally
quasi-finite, then so is the morphism on every étale chart. -/
theorem presheafImpliesHoldsOnEveryEtaleChart_locallyQuasiFinite :
    PresheafImpliesHoldsOnEveryEtaleChart B S hS
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) :=
  presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp B S hS _ fun i p (_ : Etale i) hp ↦ by
    have : LocallyOfFiniteType p := hp.1
    have : LocallyQuasiFinite p := hp.2
    have : LocallyQuasiFinite i := (locallyQuasiFinite_of_etale i).2
    exact ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.Space

end
