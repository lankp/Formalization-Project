/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.EtaleCanonicalDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PairChartNaturality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackSlice

/-!
# Finite type of a module is local for the étale topology

Let `Yᵢ ⟶ X` be étale morphisms of algebraic spaces whose charts are cover dense in the small étale
site of `X`. An `𝒪_X`-module whose restriction to each `Yᵢ` is of finite type is of finite type.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits SheafOfModules

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Generating sections transfer from a chart of `Y` to the composite chart of `X`. For an étale
`f : Y ⟶ X`, an `𝒪_X`-module `M` and a chart `V` of `Y`, generating sections of the restriction of
`M|_Y` to `V` give generating sections of the restriction of `M` to the composite chart `f ∘ V`,
indexed by the same type. -/
def generatingSectionsOverPostcomp {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C)
    (σ : (((etaleModulePullback B S hS f hf).obj M).over V).GeneratingSections) :
    (M.over ((ringedSitePostcomp B S hS f hf).obj V)).GeneratingSections :=
  let e := overPostcompModuleEquivalence B S hS f hf V
  have : PreservesColimitsOfSize.{u, u} e.inverse :=
    e.symm.toAdjunction.leftAdjoint_preservesColimits
  GeneratingSections.equivOfIso
    (e.unitIso.app (M.over ((ringedSitePostcomp B S hS f hf).obj V))).symm
    ((GeneratingSections.equivOfIso
      (overPostcompModuleEquivalenceObjIso B S hS f hf V M).symm σ).map e.inverse
        (overPostcompModuleEquivalenceInverseUnitIso B S hS f hf V))

/-- The generating sections of the restriction to the composite chart are finitely many if the given
ones are. -/
instance generatingSectionsOverPostcomp_isFiniteType {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C)
    (σ : (((etaleModulePullback B S hS f hf).obj M).over V).GeneratingSections)
    [σ.IsFiniteType] : (generatingSectionsOverPostcomp B S hS f hf M V σ).IsFiniteType :=
  ⟨inferInstanceAs (Finite σ.I)⟩

namespace QuasiCoherentDescent

variable {I : Type u} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- If the charts of étale morphisms `Yᵢ ⟶ X` are cover dense in the small étale site of `X` and,
for each `i`, the charts `q i k` of `Yᵢ` cover the terminal object, then so do the composite charts
of `X`. -/
theorem coversTop_postcomp_of_isCoverDense
    [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]
    {J : I → Type*} (q : ∀ i, J i → (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).C)
    (hq : ∀ i, (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).J.CoversTop (q i)) :
    (smallEtaleRingedSite B S hS X.1 X.2).J.CoversTop
      (fun z : Σ i, J i ↦ (ringedSitePostcomp B S hS (f z.1) (hf z.1)).obj (q z.1 z.2)) := by
  intro W
  refine (smallEtaleRingedSite B S hS X.1 X.2).J.transitive
    ((memberFunctor B S hS Yi f hf).is_cover_of_isCoverDense
      (SmallEtale.topology B S hS X.1) W) _ ?_
  rintro W' g ⟨⟨p, a, -, -⟩⟩
  have hle : Sieve.functorPushforward (ringedSitePostcomp B S hS (f p.1) (hf p.1))
      (Sieve.ofObjects (q p.1) p.2) ≤
      Sieve.ofObjects (fun z : Σ i, J i ↦
        (ringedSitePostcomp B S hS (f z.1) (hf z.1)).obj (q z.1 z.2))
        ((ringedSitePostcomp B S hS (f p.1) (hf p.1)).obj p.2) := by
    rintro T r ⟨Z₀, r₀, c, hr₀, rfl⟩
    obtain ⟨k, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp hr₀
    exact (Sieve.mem_ofObjects_iff _ _).2
      ⟨⟨p.1, k⟩, ⟨c ≫ (ringedSitePostcomp B S hS (f p.1) (hf p.1)).map b⟩⟩
  have hcov := (smallEtaleRingedSite B S hS X.1 X.2).J.pullback_stable a
    ((smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering hle
      ((SmallEtale.coverPreserving_smallEtalePostcomp B S hS (f p.1)
        (hf p.1)).cover_preserve (hq p.1 p.2)))
  refine (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering (fun T b hb ↦ ?_) hcov
  obtain ⟨k, ⟨c⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp hb
  exact (Sieve.mem_ofObjects_iff _ _).2 ⟨k, ⟨c⟩⟩

/-- Let `Yᵢ ⟶ X` be étale morphisms whose charts are cover dense in the small étale site of `X`. An
`𝒪_X`-module whose étale restriction to every `Yᵢ` is of finite type is of finite type. -/
theorem isFiniteType_of_forall_etaleModulePullback
    [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]
    (M : Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ i, ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M).IsFiniteType) :
    M.IsFiniteType := by
  choose q hq using fun i ↦
    SheafOfModules.IsFiniteType.exists_localGeneratorsData.{u}
      ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M)
  refine ⟨⟨{ I := Σ i : I, (q i).I
             X := fun z ↦ (ringedSitePostcomp B S hS (f z.1) (hf z.1)).obj ((q z.1).X z.2)
             coversTop := coversTop_postcomp_of_isCoverDense B S hS Yi f hf (fun i ↦ (q i).X)
               fun i ↦ (q i).coversTop
             generators := fun z ↦ generatingSectionsOverPostcomp B S hS (f z.1) (hf z.1) M
               ((q z.1).X z.2) ((q z.1).generators z.2) }, ⟨fun z ↦ ?_⟩⟩⟩
  have := (hq z.1).isFiniteType z.2
  exact generatingSectionsOverPostcomp_isFiniteType B S hS (f z.1) (hf z.1) M _ _

end QuasiCoherentDescent

end AlgebraicGeometry.Space
