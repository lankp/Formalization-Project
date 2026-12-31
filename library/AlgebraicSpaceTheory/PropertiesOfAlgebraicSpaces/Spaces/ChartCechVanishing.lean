/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartCechVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSite
public import SchemeTheory.Descent.Topologies.CechVanishingStandardCovering

/-!
# Čech vanishing at an affine étale chart of an algebraic space

Let `F` be an algebraic space over `S`, let `W` be an affine étale chart of `F`, and let
`{V_i ⟶ W}` be a finite covering family of affine étale charts.  The higher Čech cohomology of this
family vanishes, with coefficients the presheaf `𝓕ᵃ` of a quasi-coherent module `𝓕` on the scheme
of `W`.  This is case (a) of Stacks 03FJ on the small étale site of `F`.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.sliceHypercover`: a family with target `W`, as a family in the
  slice at `W` with target the terminal object.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.exists_mem_arrows_mem_range`: covering sieves are jointly
  surjective.
* `AlgebraicGeometry.Space.SmallEtale.isStandardCovering_sliceHypercover_map`: a finite covering
  family of affine charts is a standard étale covering of schemes.
* `AlgebraicGeometry.Space.SmallEtale.isZero_cechCohomology_succ_of_associatedPresheafIso`: the
  vanishing for a presheaf whose restriction to the slice at `W` is `𝓕ᵃ`.
* `AlgebraicGeometry.Space.SmallEtale.isZero_cechCohomology_succ_of_essSurj_at`: the vanishing for
  an `𝒪_F`-module.

## References

* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
* [Stacks Project, Tag 03FI](https://stacks.math.columbia.edu/tag/03FI)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03X9](https://stacks.math.columbia.edu/tag/03X9)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.CechSite

universe v u

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Covering sieves are jointly surjective -/

/-- A covering sieve of the small étale site of `F` is jointly surjective: every point of the scheme
of the chart lies in the image of a member of the sieve. -/
theorem exists_mem_arrows_mem_range {V : SmallEtale B S hS F} {R : Sieve V}
    (hR : R ∈ topology B S hS F V) (x : chartScheme V) :
    ∃ (Z : SmallEtale B S hS F) (g : Z ⟶ V), R g ∧
      x ∈ Set.range ((toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map g) := by
  obtain ⟨Rp, hRp, hle⟩ := (mem_topology_iff B S hS F).mp hR
  obtain ⟨E, rfl, hE⟩ := (mem_precoverage_iff B S hS F).mp hRp
  have hcov : (E.map (toOver B S hS F ⋙ BigFppfOver.toScheme B S hS)).presieve₀ ∈
      Scheme.etalePrecoverage (chartScheme V) := hE.2
  obtain ⟨i, hi⟩ := ((Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).mp hcov).1 x
  exact ⟨E.X i, E.f i, hle _ _ (Presieve.ofArrows.mk i), hi⟩

/-- A family of étale charts that generates a covering sieve is jointly surjective on the
schemes. -/
theorem iUnion_range_eq_univ_of_sieve₀_mem_topology {W : SmallEtale B S hS F}
    (E : PreZeroHypercover.{v} W) (hE : E.sieve₀ ∈ topology B S hS F W) :
    (⋃ i, Set.range ((toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map (E.f i)))
      = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
  obtain ⟨Z, g, hg, hx⟩ := exists_mem_arrows_mem_range B S hS F hE x
  obtain ⟨Y, h, f', hf', rfl⟩ := hg
  obtain ⟨i⟩ := hf'
  obtain ⟨y, hy⟩ := hx
  refine Set.mem_iUnion.2 ⟨i, (toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map h y, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp]
  exact hy

/-! ### The covering family, lifted into the slice at the covered chart -/

variable (W : SmallEtale B S hS F)

/-- A family of étale charts with target `W`, as a family in the slice `Over W` whose target is the
terminal object. -/
def sliceHypercover (E : PreZeroHypercover.{u} W) :
    PreZeroHypercover.{u} (Over.mk (𝟙 W)) where
  I₀ := E.I₀
  X i := Over.mk (E.f i)
  f i := Over.homMk (E.f i) (by simp)

/-- A finite covering family of the affine chart `W` by affine charts gives a standard étale
covering of schemes, a finite jointly surjective family of étale morphisms of affine schemes. -/
theorem isStandardCovering_sliceHypercover_map (hW : IsAffine (chartScheme W))
    (E : PreZeroHypercover.{u} W) (hfin : Finite E.I₀)
    (haff : ∀ i, IsAffine (chartScheme (E.X i)))
    (hcov : E.sieve₀ ∈ topology B S hS F W) :
    letI : IsAffine ((sliceToOver B S hS F W).obj (Over.mk (𝟙 W))).left := hW
    IsStandardCovering .etale
      (fun i ↦ (((sliceHypercover B S hS F W E).map (sliceToOver B S hS F W)).X i).left)
      (fun i ↦ (((sliceHypercover B S hS F W E).map (sliceToOver B S hS F W)).f i).left) :=
  let : IsAffine ((sliceToOver B S hS F W).obj (Over.mk (𝟙 W))).left := hW
  { finite_index := hfin
    affine_source := haff
    jointly_surjective := iUnion_range_eq_univ_of_sieve₀_mem_topology B S hS F E hcov
    standard := fun i ↦ etale_sliceToOver_obj_hom B S hS F W (Over.mk (E.f i)) }

/-! ### The vanishing -/

/-- The higher Čech cohomology of `sliceHypercover` with coefficients `𝓕ᵃ` vanishes, for a finite
covering family of the affine chart `W` by affine charts. -/
theorem isZero_cechCohomology_sliceHypercover_associatedPresheaf
    (hW : IsAffine (chartScheme W))
    (E : PreZeroHypercover.{u} W) (hfin : Finite E.I₀)
    (haff : ∀ i, IsAffine (chartScheme (E.X i)))
    (hcov : E.sieve₀ ∈ topology B S hS F W)
    (M : (chartScheme W).Modules) [M.IsQuasicoherent] (p : ℕ) (hp : 0 < p) :
    letI : HasFiniteLimits (Over (Over.mk (𝟙 W))) := hasFiniteLimits_of_hasTerminal_and_pullbacks
    IsZero (cechCohomology (sliceHypercover B S hS F W E)
      (DCAG.Sites.associatedPresheaf (chartScheme W) M (sliceToOver B S hS F W)) p) := by
  let : IsAffine (chartScheme W) := hW
  let : HasFiniteLimits (Over (Over.mk (𝟙 W))) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  let : IsAffine ((sliceToOver B S hS F W).obj (Over.mk (𝟙 W))).left := hW
  let : HasFiniteLimits (Over ((sliceToOver B S hS F W).obj (Over.mk (𝟙 W)))) :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  have hslice : ∀ (n : ℕ) (i : Fin (n + 1) → (sliceHypercover B S hS F W E).I₀),
      IsIso (cechProductMapOfFunctor (sliceToOver B S hS F W)
        (sliceHypercover B S hS F W E) n i) := by
    intro n i
    let := DCAG.Sites.preservesLimit_fibreProducts_overPost (sliceToOver B S hS F W)
      (sliceHypercover B S hS F W E)
      (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance) n i
    exact isIso_cechProductMapOfFunctor (sliceToOver B S hS F W)
      (sliceHypercover B S hS F W E) n i
  exact (isZero_cechCohomology_succ_quasiCoherentPresheaf
      ((sliceToOver B S hS F W).obj (Over.mk (𝟙 W))) .etale M
      ((sliceHypercover B S hS F W E).map (sliceToOver B S hS F W))
      (isStandardCovering_sliceHypercover_map B S hS F W hW E hfin haff hcov) p hp).of_iso
    (cechCohomologyIsoOfFunctor (sliceToOver B S hS F W) (sliceHypercover B S hS F W E)
      (quasiCoherentPresheafFunctor (chartScheme W) M) hslice p).symm

/-- Let `P` be an abelian presheaf on the small étale site of `F` whose restriction to the slice at
the affine chart `W` is the presheaf `𝓕ᵃ` of a quasi-coherent module `𝓕` on the scheme of `W`. The
Čech cohomology of `P` in positive degrees vanishes for every finite covering family of `W` by
affine charts. -/
theorem isZero_cechCohomology_succ_of_associatedPresheafIso
    (hW : IsAffine (chartScheme W))
    (E : PreZeroHypercover.{u} W) (hfin : Finite E.I₀)
    (haff : ∀ i, IsAffine (chartScheme (E.X i)))
    (hcov : E.sieve₀ ∈ topology B S hS F W)
    (M : (chartScheme W).Modules) [M.IsQuasicoherent]
    (P : (SmallEtale B S hS F)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (e : (Over.forget W).op ⋙ P ≅
      DCAG.Sites.associatedPresheaf (chartScheme W) M (sliceToOver B S hS F W))
    (p : ℕ) (hp : 0 < p) :
    letI : HasFiniteLimits (Over W) := hasFiniteLimits_of_hasTerminal_and_pullbacks
    IsZero (cechCohomology E P p) := by
  let : HasFiniteLimits (Over W) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  let : HasFiniteLimits (Over (Over.mk (𝟙 W))) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  let hpW : ∀ (n : ℕ)
      (i : Fin (n + 1) → ((sliceHypercover B S hS F W E).map (Over.forget W)).I₀),
      HasProduct (fun a ↦
        Over.mk (((sliceHypercover B S hS F W E).map (Over.forget W)).f (i a))) :=
    fun n i ↦ (inferInstance : HasProduct (fun a ↦ Over.mk (E.f (i a))))
  have hforget : ∀ (n : ℕ) (i : Fin (n + 1) → (sliceHypercover B S hS F W E).I₀),
      IsIso (cechProductMapOfFunctor (Over.forget W) (sliceHypercover B S hS F W E) n i) := by
    intro n i
    let := DCAG.Sites.preservesLimit_fibreProducts_overPost (Over.forget W)
      (sliceHypercover B S hS F W E)
      (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance) n i
    exact isIso_cechProductMapOfFunctor (Over.forget W) (sliceHypercover B S hS F W E) n i
  have hcoeff : IsZero (cechCohomology (sliceHypercover B S hS F W E)
      ((Over.forget W).op ⋙ P) p) :=
    (isZero_cechCohomology_sliceHypercover_associatedPresheaf B S hS F W hW E hfin haff hcov M p
      hp).of_iso
      ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) p).mapIso
        ((DCAG.CechSite.cechComplexFunctor (sliceHypercover B S hS F W E)).mapIso e))
  exact hcoeff.of_iso (cechCohomologyIsoOfFunctor (Over.forget W)
    (sliceHypercover B S hS F W E) P hforget p)

/-- Let `K` be an `𝒪_F`-module whose restriction to the slice at the affine chart `W` is isomorphic
to the module of a quasi-coherent module on the scheme of `W`. The Čech cohomology of `K` in
positive degrees vanishes for every finite covering family of `W` by affine charts. -/
theorem isZero_cechCohomology_succ_of_essSurj_at {hF : IsAlgebraicSpace B S hS F}
    (hW : IsAffine (chartScheme W))
    (E : PreZeroHypercover.{u} W) (hfin : Finite E.I₀)
    (haff : ∀ i, IsAffine (chartScheme (E.X i)))
    (hcov : E.sieve₀ ∈ topology B S hS F W)
    (K : Modules.{u, u} B S hS F hF)
    (hEss : ∃ (M : (chartScheme W).Modules) (_ : M.IsQuasicoherent)
      (hM : Presheaf.IsSheaf ((topology B S hS F).over W)
        (DCAG.Sites.associatedPresheaf (chartScheme W) M (sliceToOver B S hS F W))),
      Nonempty (sliceModule B S hS F hF W K ≅ sliceAssociatedModule B S hS F hF W M hM))
    (p : ℕ) (hp : 0 < p) :
    letI : HasFiniteLimits (Over W) := hasFiniteLimits_of_hasTerminal_and_pullbacks
    IsZero (cechCohomology E
      ((sheafToPresheaf (topology B S hS F) AddCommGrpCat.{u}).obj
        ((SheafOfModules.toSheaf
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS F hF).O))).obj K)) p) := by
  obtain ⟨M, hMqc, hM, ⟨α⟩⟩ := hEss
  let := hMqc
  exact isZero_cechCohomology_succ_of_associatedPresheafIso B S hS F W hW E hfin haff hcov M
    ((sheafToPresheaf (topology B S hS F) AddCommGrpCat.{u}).obj
      ((SheafOfModules.toSheaf
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).obj K))
    ((sheafToPresheaf ((topology B S hS F).over W) AddCommGrpCat.{u}).mapIso
      ((SheafOfModules.toSheaf (sliceRingSheaf B S hS F hF W)).mapIso α)) p hp

end AlgebraicGeometry.Space.SmallEtale

end
