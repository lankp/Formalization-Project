/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartAffineOpenCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalChartDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteCoproductLargeValued
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The disjoint union of the affine opens of an étale chart

Let $V$ be an étale chart of an algebraic space $X$. The disjoint union $V'$ of the affine opens of
$V$ is an étale chart of $X$. A sheaf of algebras has a surjective restriction map from $V'$ to each
of these opens.

## Main results

* `AlgebraicGeometry.Space.exists_chart_affineOpenCoproduct`: the chart $V'$.
* `AlgebraicGeometry.Space.AlgebraSheaf.exists_surjective_map_affineOpens`: the restriction maps of
  a sheaf of algebras from $V'$ are surjective.
-/

public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let $V_0$ be covered by the affine opens $W$ of an étale chart $V$. A morphism $V_0 \to V$ which
restricts to the inclusion on each $W$ is étale. -/
private theorem etale_map_of_forall_comp_eq_chartOpenOverι {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (V : SmallEtale B S hS F) {V₀ : BigFppfOver B S hS}
    (j : ∀ W : (chartScheme V).affineOpens,
      chartOpenOver B S hS V (W : (chartScheme V).Opens) ⟶ V₀)
    (hj : ∀ W, AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j W)))
    (hcov : ∀ x : (BigFppfOver.toScheme B S hS).obj V₀,
      ∃ W, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (j W)))
    (q : V₀ ⟶ V.obj.left)
    (hq : ∀ W, j W ≫ q = chartOpenOverι B S hS V (W : (chartScheme V).Opens)) :
    Etale ((BigFppfOver.toScheme B S hS).map q) := by
  have : IsZariskiLocalAtSource (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
  refine MorphismProperty.IsLocalAtSource.of_forall_comp (K := Scheme.zariskiPrecoverage)
    (R := Presieve.ofArrows
      (fun W : (chartScheme V).affineOpens ↦ (BigFppfOver.toScheme B S hS).obj
        (chartOpenOver B S hS V (W : (chartScheme V).Opens)))
      fun W ↦ (BigFppfOver.toScheme B S hS).map (j W))
    ((Scheme.ofArrows_mem_precoverage_iff
      (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})).2 ⟨hcov, hj⟩) ?_
  rintro U' _ ⟨W⟩
  rw [← Functor.map_comp, hq W]
  exact inferInstanceAs (Etale (W : (chartScheme V).Opens).ι)

/-- For an étale chart $V$ of an algebraic space there are an étale chart $V'$ and monomorphisms
$W \to V'$, for the affine opens $W$ of $V$, which cover $V'$ and have empty intersections. -/
theorem exists_chart_affineOpenCoproduct {X : AlgebraicSpaces B S hS}
    (V : SmallEtale B S hS X.1) :
    ∃ (V' : SmallEtale B S hS X.1)
      (j : ∀ W : (chartScheme V).affineOpens,
        (chartOpens B S hS V).obj (W : (chartScheme V).Opens) ⟶ V'),
      (∀ W, Mono (j W)) ∧
      Sieve.ofArrows (fun W : (chartScheme V).affineOpens ↦
          (chartOpens B S hS V).obj (W : (chartScheme V).Opens)) j ∈
        SmallEtale.topology B S hS X.1 V' ∧
      (∀ W W' : (chartScheme V).affineOpens, W ≠ W' →
        ∀ {Z : SmallEtale B S hS X.1}
          (a : Z ⟶ (chartOpens B S hS V).obj (W : (chartScheme V).Opens))
          (b : Z ⟶ (chartOpens B S hS V).obj (W' : (chartScheme V).Opens)),
          a ≫ j W = b ≫ j W' → (⊥ : Sieve Z) ∈ SmallEtale.topology B S hS X.1 Z) := by
  classical
  obtain ⟨V₀, jj, hjjoi, hjjcov, ⟨hsch⟩, ⟨hsite⟩, -⟩ :=
    BigFppfOver.exists_isColimitUliftYoneda_of_size_le B S hS
      (fun W : (chartScheme V).affineOpens ↦ (SmallEtale.toOver B S hS X.1).obj
        ((chartOpens B S hS V).obj (W : (chartScheme V).Opens)))
      V.obj.left.left.property (chartScheme V).mk_affineOpens_le_size
      (fun W ↦ Scheme.size_coe_opens_le (chartScheme V) (W : (chartScheme V).Opens))
  let q : V₀ ⟶ V.obj.left := Cofan.IsColimit.desc hsite
    fun W ↦ chartOpenOverι B S hS V (W : (chartScheme V).Opens)
  have hq (W) : jj W ≫ q = chartOpenOverι B S hS V (W : (chartScheme V).Opens) :=
    Cofan.IsColimit.fac hsite _ W
  have hqet := etale_map_of_forall_comp_eq_chartOpenOverι B S hS V jj hjjoi hjjcov q hq
  refine ⟨⟨CostructuredArrow.mk (yoneda.map q ≫ V.obj.hom),
      etale_comp_of_scheme B S hS q V.obj.hom hqet V.property⟩,
    fun W ↦ ObjectProperty.homMk (CostructuredArrow.homMk (jj W) ?_), fun W ↦ ?_, ?_, ?_⟩
  · change yoneda.map (jj W) ≫ yoneda.map q ≫ V.obj.hom =
      yoneda.map (chartOpenOverι B S hS V (W : (chartScheme V).Opens)) ≫ V.obj.hom
    rw [← hq W]
    exact (yoneda.map_comp_assoc (jj W) q V.obj.hom).symm
  · exact SmallEtale.mono_of_mono_toOver_map B S hS
      (mono_of_isColimit_toScheme B S hS _ V₀ jj hsch W)
  · refine SmallEtale.ofArrows_mem_topology B S hS X.1 _ _
      (_root_.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff.2 ⟨hjjcov, fun W ↦ ?_⟩)
    have := hjjoi W
    exact inferInstanceAs (Etale ((BigFppfOver.toScheme B S hS).map (jj W)))
  · intro W W' hWW' Z a b hab
    refine SmallEtale.bot_mem_topology B S hS X.1 Z ?_
    have h := congrArg (SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).map hab
    rw [Functor.map_comp, Functor.map_comp] at h
    exact isEmpty_of_commSq_of_isColimit_cofanMk hsch hWW' h

/-- For a sheaf of algebras $\mathcal A$ and an étale chart $V$ there is an étale chart $V'$ such
that $\mathcal A(V')$ maps onto $\mathcal A(W)$ for every affine open $W$ of $V$. -/
theorem AlgebraSheaf.exists_surjective_map_affineOpens {X : AlgebraicSpaces B S hS}
    (A : AlgebraSheaf.{u, u} B S hS X.1 X.2) (V : SmallEtale B S hS X.1) :
    ∃ V' : SmallEtale B S hS X.1, ∀ W : (chartScheme V).affineOpens,
      ∃ k : (chartOpens B S hS V).obj (W : (chartScheme V).Opens) ⟶ V',
        Function.Surjective ((CategoryTheory.forget CommRingCat.{u}).map
          (A.right.obj.map k.op)) := by
  classical
  obtain ⟨V', j, hmono, hcov, hdisj⟩ := exists_chart_affineOpenCoproduct B S hS V
  have hsheaf : Presieve.IsSheaf (SmallEtale.topology B S hS X.1)
      (A.right.obj ⋙ CategoryTheory.forget CommRingCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf _ A.right.property)
  refine ⟨V', fun W ↦ ⟨j W, fun s ↦ ?_⟩⟩
  obtain ⟨t, ht, -⟩ := hsheaf.existsUnique_section_of_disjoint_arrows j hcov hmono hdisj
    (Function.update (fun W' : (chartScheme V).affineOpens ↦
      (0 : A.right.obj.obj (op ((chartOpens B S hS V).obj
        (W' : (chartScheme V).Opens))))) W s)
  exact ⟨t, by simpa using ht W⟩

end AlgebraicGeometry.Space
