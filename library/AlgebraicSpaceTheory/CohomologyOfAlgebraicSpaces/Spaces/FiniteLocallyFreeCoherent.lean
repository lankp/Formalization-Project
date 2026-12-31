/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteLocallyFreeCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# Finite locally free modules on a locally Noetherian algebraic space are coherent

A finite locally free module is of finite presentation, hence quasi-coherent, and of finite type.

## Main results

* `SheafOfModules.isFinitePresentationOnSite_of_isFiniteLocallyFreeOnSite`: a finite locally free
  sheaf of modules on a site is of finite presentation.
* `isFiniteType_of_isFiniteLocallyFreeOnSite`: on an algebraic space it is of finite type.
* `isCoherent_of_isFiniteLocallyFreeOnSite`: on a locally Noetherian one it is coherent.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DL, 07UB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u v w m

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A finite direct sum of copies of `E` has projections with the usual identities. -/
private theorem exists_projections_of_isColimit_cofan {n : ℕ} {E N : SheafOfModules.{w} R}
    (ι : ∀ _ : Fin n, E ⟶ N) (hN : IsColimit (Cofan.mk N ι)) :
    ∃ π : Fin n → (N ⟶ E), (∀ i, ι i ≫ π i = 𝟙 E) ∧ (∀ i j, j ≠ i → ι j ≫ π i = 0) ∧
      ∑ i, π i ≫ ι i = 𝟙 N := by
  classical
  let π : Fin n → (N ⟶ E) := fun i ↦
    Cofan.IsColimit.desc hN (fun j ↦ if j = i then 𝟙 E else 0)
  have hfac : ∀ i j, ι j ≫ π i = if j = i then 𝟙 E else 0 := fun i j ↦ by
    have h := Cofan.IsColimit.fac hN (fun j ↦ if j = i then 𝟙 E else 0) j
    rwa [cofan_mk_inj] at h
  have hfac1 : ∀ i, ι i ≫ π i = 𝟙 E := fun i ↦ by simpa using hfac i i
  have hfac0 : ∀ i j, j ≠ i → ι j ≫ π i = 0 := fun i j h ↦ by simpa [h] using hfac i j
  refine ⟨π, hfac1, hfac0, Cofan.IsColimit.hom_ext hN _ _ fun j ↦ ?_⟩
  simp only [cofan_mk_inj, Preadditive.comp_sum]
  rw [Finset.sum_eq_single j]
  · rw [← Category.assoc, hfac1 j, Category.id_comp]
    exact (Category.comp_id (ι j)).symm
  · intro i _ hij
    rw [← Category.assoc, hfac0 i j (Ne.symm hij), Limits.zero_comp]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The sections of a finite direct sum of copies of a sheaf of modules `E` are the finite families
of sections of `E`, naturally in the object of the site. -/
theorem exists_piEquiv_of_isColimit_cofan {n : ℕ} {E N : SheafOfModules.{w} R}
    (ι : ∀ _ : Fin n, E ⟶ N) (hN : IsColimit (Cofan.mk N ι)) :
    ∃ θ : ∀ X : Cᵒᵖ, (N.val.obj X) ≃ₗ[R.obj.obj X] (Fin n → E.val.obj X),
      ∀ ⦃X Y : Cᵒᵖ⦄ (g : X ⟶ Y) (x : N.val.obj X) (i : Fin n),
        θ Y (N.val.map g x) i = E.val.map g (θ X x i) := by
  obtain ⟨π, hfac1, hfac0, htot⟩ := exists_projections_of_isColimit_cofan ι hN
  have hΨΘ : ∀ (X : Cᵒᵖ) (x : N.val.obj X),
      ∑ i, (ι i).val.app X ((π i).val.app X x) = x := by
    intro X x
    have h := app_sum Finset.univ (fun i ↦ π i ≫ ι i) X x
    rw [htot] at h
    exact h.symm
  have hΘΨ : ∀ (X : Cᵒᵖ) (y : Fin n → E.val.obj X) (i : Fin n),
      (π i).val.app X (∑ j, (ι j).val.app X (y j)) = y i := by
    intro X y i
    rw [map_sum, Finset.sum_eq_single i]
    · exact congrFun (congrArg (fun φ : E ⟶ E ↦ fun z ↦ (φ.val.app X) z) (hfac1 i)) (y i)
    · intro j _ hji
      exact congrFun (congrArg (fun φ : E ⟶ E ↦ fun z ↦ (φ.val.app X) z) (hfac0 i j hji)) (y j)
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨fun X ↦ LinearEquiv.ofBijective (LinearMap.pi fun i ↦ ((π i).val.app X).hom)
    (Function.bijective_iff_has_inverse.2
      ⟨fun y ↦ ∑ i, (ι i).val.app X (y i), hΨΘ X, fun y ↦ funext (hΘΨ X y)⟩), ?_⟩
  intro X Y g x i
  exact PresheafOfModules.naturality_apply (π i).val g x

/-- The sections of a finite direct sum of copies of the structure sheaf are the finitely supported
families of its sections, naturally in the object of the site. -/
theorem exists_finsuppEquiv_of_isColimit_cofan {n : ℕ} {N : SheafOfModules.{w} R}
    (ι : ∀ _ : Fin n, SheafOfModules.unit R ⟶ N)
    (hN : IsColimit (Cofan.mk N ι)) :
    ∃ θ : ∀ X : Cᵒᵖ, (N.val.obj X) ≃ₗ[R.obj.obj X] (Fin n →₀ R.obj.obj X),
      ∀ ⦃X Y : Cᵒᵖ⦄ (g : X ⟶ Y) (x : N.val.obj X) (i : Fin n),
        θ Y (N.val.map g x) i = R.obj.map g (θ X x i) := by
  obtain ⟨θ, hθ⟩ := exists_piEquiv_of_isColimit_cofan ι hN
  exact ⟨fun X ↦ (θ X).trans
    (Finsupp.linearEquivFunOnFinite (R.obj.obj X) (R.obj.obj X) (Fin n)).symm, hθ⟩

/-- The sections of a finite free sheaf of modules are the finitely supported families of sections
of the structure sheaf, naturally in the object of the site. -/
theorem exists_finsuppEquiv_of_isFiniteFree {M : SheafOfModules.{m} R}
    (h : SheafOfModules.IsFiniteFree R M) :
    ∃ (n : ℕ) (ψ : ∀ X : Cᵒᵖ, (M.val.obj X) ≃ₗ[R.obj.obj X] (Fin n →₀ R.obj.obj X)),
      ∀ ⦃X Y : Cᵒᵖ⦄ (g : X ⟶ Y) (x : M.val.obj X) (i : Fin n),
        ψ Y (M.val.map g x) i = R.obj.map g (ψ X x i) := by
  obtain ⟨n, N, ι, ⟨hcol⟩, e, he⟩ := h
  obtain ⟨θ, hθ⟩ := exists_finsuppEquiv_of_isColimit_cofan ι hcol
  refine ⟨n, fun X ↦ (e X).symm.trans (θ X), ?_⟩
  have ht : ∀ (X : Cᵒᵖ) (z : M.val.obj X),
      ((e X).symm.trans (θ X)) z = θ X ((e X).symm z) := fun _ _ ↦ rfl
  intro X Y g x i
  obtain ⟨y, rfl⟩ : ∃ y, x = e X y := ⟨(e X).symm x, ((e X).apply_symm_apply x).symm⟩
  simp only [ht, ← he g y, LinearEquiv.symm_apply_apply]
  exact Eq.trans (congrArg (fun z ↦ (θ Y z) i) ((e Y).symm_apply_apply _)) (hθ g y i)

end DCAG.SheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A finite free sheaf of modules has a finite global presentation. -/
theorem hasFiniteGlobalPresentation_of_isFiniteFree {M : SheafOfModules.{m} R}
    (h : SheafOfModules.IsFiniteFree R M) : M.HasFiniteGlobalPresentation := by
  obtain ⟨n, N, ι, ⟨hc⟩, e, he⟩ := h
  let L : SheafOfModules.{w} R ⥤ SheafOfModules.{max u v w m} R :=
    SheafOfModules.uliftForPresentationFunctor.{u, v, w, w, max u v m} (R := R)
  have hpb : PreservesBiproduct (fun _ : Fin n ↦ SheafOfModules.unit R) L :=
    preservesBiproduct_of_preservesProduct L
  have hpc : PreservesColimit
      (Discrete.functor (fun _ : Fin n ↦ SheafOfModules.unit R)) L :=
    preservesCoproduct_of_preservesBiproduct L
  have hcol : IsColimit (Cofan.mk (L.obj N) (fun i ↦ L.map (ι i))) :=
    Cofan.isColimitMapCoconeEquiv _ _ (Cofan.mk N ι) (isColimitOfPreserves _ hc)
  let Mup : SheafOfModules.{max u v w m} R :=
    SheafOfModules.uliftForPresentation.{u, v, w, m, max u v w} M
  have bIso : L.obj N ≅ Mup := by
    refine (SheafOfModules.fullyFaithfulForget R).preimageIso (PresheafOfModules.isoMk ?_ ?_)
    · exact fun X ↦ (ULift.moduleEquiv.trans ((e X).trans ULift.moduleEquiv.symm)).toModuleIso
    · intro X Y g
      ext x
      exact congrArg ULift.up (he g x.down)
  exact ⟨n, n, L.obj N, L.obj N, fun i ↦ L.map (ι i), fun i ↦ L.map (ι i), ⟨hcol⟩, ⟨hcol⟩,
    0, bIso.hom, by rw [zero_comp],
    ⟨(CokernelCofork.IsColimit.ofId (0 : L.obj N ⟶ L.obj N) rfl).ofIsoColimit
      (Cofork.ext bIso (Category.id_comp _))⟩⟩

/-- A finite locally free sheaf of modules on a site is of finite presentation. -/
theorem isFinitePresentationOnSite_of_isFiniteLocallyFreeOnSite {M : SheafOfModules.{m} R}
    (h : SheafOfModules.IsFiniteLocallyFreeOnSite M) : M.IsFinitePresentationOnSite where
  locally_hasFiniteGlobalPresentation U := by
    obtain ⟨I, V, f, hf, hfree⟩ := h U
    exact ⟨I, V, f, hf, fun i ↦ hasFiniteGlobalPresentation_of_isFiniteFree (hfree i)⟩

end SheafOfModules

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### Finite type of a finite locally free module -/

/-- Elements that a linear equivalence `M ≃ Rⁿ` carries to the standard basis form a basis: `z` is
the combination of them with the coordinates of `z` as coefficients. -/
private theorem sum_equiv_apply_smul_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}
    (ψ : M ≃ₗ[R] (Fin n →₀ R)) (e : Fin n → M) (he : ∀ i, ψ (e i) = Finsupp.single i 1) (z : M) :
    ∑ i, ψ z i • e i = z := by
  obtain rfl : ⇑(Module.Basis.ofRepr ψ) = e := funext fun i ↦ ψ.injective <| by simp [he]
  exact (Module.Basis.ofRepr ψ).sum_repr z

/-- A module that is finite free over a chart is generated by finitely many sections over the chart.
-/
theorem exists_generates_of_isFiniteFree_over {M : Modules.{u, m} B S hS F hF}
    {A : (smallEtaleRingedSite B S hS F hF).C}
    (hA : SheafOfModules.IsFiniteFree
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over A)
        (M.over A)) :
    ∃ (n : ℕ) (s : Fin n → M.val.obj (op A)),
      PresheafOfModules.Generates (smallEtaleRingedSite B S hS F hF).J M.val s := by
  classical
  obtain ⟨n, ψ, hnat⟩ := DCAG.SheafOfModules.exists_finsuppEquiv_of_isFiniteFree hA
  have hmap : ∀ (W₁ W₂ : (Over A)ᵒᵖ) (gg : W₁ ⟶ W₂) (z : (M.over A).val.obj W₁),
      ψ W₂ ((M.over A).val.map gg z)
        = Finsupp.mapRange
            ((((DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS F hF).O)).over A).obj.map gg)
            (map_zero _) (ψ W₁ z) :=
    fun _ _ gg z ↦ Finsupp.ext fun j ↦
      (hnat gg z j).trans Finsupp.mapRange_apply.symm
  refine ⟨n, fun i ↦ (ψ (op (Over.mk (𝟙 A)))).symm (Finsupp.single i 1), ?_⟩
  intro V f t
  refine ⟨⊤, (smallEtaleRingedSite B S hS F hF).J.top_mem V, fun W g _ ↦ ?_⟩
  set A' : (Over A)ᵒᵖ := op (Over.mk (𝟙 A))
  set W' : (Over A)ᵒᵖ := op (Over.mk (g ≫ f))
  set u₁ : A' ⟶ W' :=
    (Over.homMk (g ≫ f) (by simp) : Over.mk (g ≫ f) ⟶ Over.mk (𝟙 A)).op
  set u₂ : (op (Over.mk f) : (Over A)ᵒᵖ) ⟶ W' :=
    (Over.homMk g (by simp) : Over.mk (g ≫ f) ⟶ Over.mk f).op
  have hcoef : ∀ i : Fin n,
      ψ W' ((M.over A).val.map u₁ ((ψ A').symm (Finsupp.single i 1)))
        = Finsupp.single i 1 := by
    intro i
    have h := hmap A' W' u₁ ((ψ A').symm (Finsupp.single i 1))
    rw [(ψ A').apply_symm_apply, Finsupp.mapRange_single] at h
    exact h.trans (congrArg (Finsupp.single i) (map_one _))
  exact ⟨fun i ↦ ψ W' ((M.over A).val.map u₂ t) i, sum_equiv_apply_smul_eq (ψ W') _ hcoef _⟩

/-- A finite locally free module on an algebraic space is of finite type. -/
theorem isFiniteType_of_isFiniteLocallyFreeOnSite (M : Modules.{u, m} B S hS F hF)
    (hflf : SheafOfModules.IsFiniteLocallyFreeOnSite M) :
    PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS F hF).J M.val := by
  refine ⟨{A : (smallEtaleRingedSite B S hS F hF).C //
      SheafOfModules.IsFiniteFree
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over A)
          (M.over A)},
    Subtype.val, ?_, fun A ↦ exists_generates_of_isFiniteFree_over A.2⟩
  intro Z
  obtain ⟨I, V, f, hcov, hfree⟩ := hflf Z
  refine (smallEtaleRingedSite B S hS F hF).J.superset_covering ?_ hcov
  refine le_trans (Sieve.ofArrows_le_ofObjects V f) (Sieve.ofObjects_mono ?_)
  rintro X ⟨i, rfl⟩
  exact ⟨⟨V i, hfree i⟩, rfl⟩

/-! ### Coherence -/

/-- A finite locally free module on a locally Noetherian algebraic space is coherent on the small
étale site. -/
theorem isCoherentOnSite_of_isFiniteLocallyFreeOnSite
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (M : Modules.{u, m} B S hS F hF) (hflf : SheafOfModules.IsFiniteLocallyFreeOnSite M) :
    SheafOfModules.IsCoherentOnSite M :=
  have := SheafOfModules.isFinitePresentationOnSite_of_isFiniteLocallyFreeOnSite hflf
  isCoherentOnSite_of_isCartesian_of_isLocallyNoetherian B S hS F hF M
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M
      (SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentationOnSite M))
    (isFiniteType_of_isFiniteLocallyFreeOnSite M hflf)

/-- A finite locally free module on a locally Noetherian algebraic space is coherent. -/
theorem isCoherent_of_isFiniteLocallyFreeOnSite
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (M : Modules.{u, m} B S hS F hF) (hflf : SheafOfModules.IsFiniteLocallyFreeOnSite M) :
    IsCoherent B S hS F hF M :=
  have := SheafOfModules.isFinitePresentationOnSite_of_isFiniteLocallyFreeOnSite hflf
  { __ := SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentationOnSite M
    __ := isCoherentOnSite_of_isFiniteLocallyFreeOnSite M hflf }

/-- A finite locally free module on a locally Noetherian algebraic space is coherent, as an
instance. -/
@[stacks 07UB "finite locally free modules"]
instance isCoherent_of_fact_isFiniteLocallyFreeOnSite
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (M : Modules.{u, m} B S hS F hF)
    [Fact (SheafOfModules.IsFiniteLocallyFreeOnSite M)] :
    IsCoherent B S hS F hF M :=
  isCoherent_of_isFiniteLocallyFreeOnSite M Fact.out

end AlgebraicGeometry.Space

end
