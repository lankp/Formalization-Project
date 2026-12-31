/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffinePresentationSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineLocalSpanning
public import SchemeTheory.Descent.BigSiteColimits.AffineLocallySpannedDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineCokernelDescent
public import SchemeTheory.Descent.BigSiteColimits.AffineCechSheafCondition

/-!
# Surjectivity of a presentation on the sections over affine charts

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isAffine_pullback`: the chosen fibre product of affine charts
  over an affine chart is affine.
* `AlgebraicGeometry.Space.SmallEtale.isSheafFor_ofArrows_of_isPresheafCokernel_of_fppf`: a cokernel
  of presheaves of modules satisfies the sheaf condition for a finite flat covering by affine
  charts.
* `AlgebraicGeometry.Space.SmallEtale.isSheafFor_cokernel_of_isAffineOver`: the cokernel in
  presheaves of modules satisfies the sheaf condition for a finite covering of an affine chart by
  affine charts.
* `AlgebraicGeometry.Space.SmallEtale.exists_finite_affine_ofArrows_lift_cokernelDesc`: a section of
  a quotient sheaf of modules lifts to the cokernel of presheaves on a finite covering by affine
  charts.
* `AlgebraicGeometry.Space.SmallEtale.surjective_val_app_of_isSheafFor_affine`: an epimorphism from
  a sheaf of modules is surjective on the sections over an affine chart if the cokernel of
  presheaves is separated and a sheaf for coverings by affine charts.
* `AlgebraicGeometry.Space.SmallEtale.surjective_val_app_of_isSheafFor_affine_of_injective_map`: the
  statement of `surjective_val_app_of_isSheafFor_affine` with injectivity of restriction in place of
  separatedness.
* `AlgebraicGeometry.Space.SmallEtale.surjective_val_app_of_isSheafFor_affine_of_isColimit`: the
  quotient map of a presentation is surjective on the sections over an affine chart if the cokernel
  of presheaves is a sheaf for coverings by affine charts.
* `AlgebraicGeometry.Space.SmallEtale.surjective_val_app_of_isColimit_of_isAffineOver`: the quotient
  map of a presentation is surjective on the sections over an affine chart.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe z r m t u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace SmallEtale

/-- The scheme of a chart over `V`. -/
local notation "Sch(" W ")" =>
  Functor.obj (BigFppfOver.toScheme B S hS)
    (Functor.obj (SmallEtale.toOver B S hS F) (Over.left W :))

/-! ### Fibre products in a slice, for the objects the sheaves are indexed by -/

section Pullbacks

/-- The localization of the small étale site at a chart has fibre products. -/
theorem hasPullbacks_over (V : SmallEtale B S hS F) : HasPullbacks (Over V) := inferInstance

variable (hF : IsAlgebraicSpace B S hS F)

/-- A fibre product of affine charts over an affine chart is affine. -/
theorem isAffine_of_isPullback_over {V : (smallEtaleRingedSite B S hS F hF).C}
    {W Y Z Pb : Over V} {fst : Pb ⟶ Y} {snd : Pb ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W}
    (h : IsPullback fst snd f g)
    (hW : IsAffine Sch(W))
    (hY : IsAffine Sch(Y))
    (hZ : IsAffine Sch(Z)) :
    IsAffine Sch(Pb) :=
  isAffine_of_isPullback B S hS F h hW hY hZ

/-- The chosen fibre product of affine charts over an affine chart is affine. -/
theorem isAffine_pullback {V : (smallEtaleRingedSite B S hS F hF).C} [HasPullbacks (Over V)]
    {W Y Z : Over V} (f : Y ⟶ W) (g : Z ⟶ W)
    (hW : IsAffine Sch(W))
    (hY : IsAffine Sch(Y))
    (hZ : IsAffine Sch(Z)) :
    IsAffine Sch((CategoryTheory.Limits.pullback f g : Over V)) :=
  isAffine_of_isPullback B S hS F (IsPullback.of_hasPullback f g) hW hY hZ

end Pullbacks

/-! ### The sheaf condition for the presheaf cokernel of a presentation -/

section SheafCondition

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C}
  {K I : Type z}
  {Q P : SheafOfModules.{max t u}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)}
  {N : PresheafOfModules.{max t u}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V).obj}
  (κ : ∀ _ : K, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ Q)
  (ι : ∀ _ : I, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ P)
  (hQ : IsColimit (Cofan.mk Q κ)) (hP : IsColimit (Cofan.mk P ι))
  (a : Q ⟶ P) (π : P.val ⟶ N) (hπ : PresheafOfModules.IsPresheafCokernel a.val π)

include κ ι hQ hP hπ in
/-- The sections of a cokernel of presheaves over a fibre product of affine charts `Y₁` and `Y₂`
over `W` are the base change of those over `W`, compatibly with those over `Y₁` and `Y₂`. -/
private theorem exists_pair_gammaBaseChange {W Y₁ Y₂ T : Over V} {q₁ : T ⟶ Y₁} {q₂ : T ⟶ Y₂}
    {g₁ : Y₁ ⟶ W} {g₂ : Y₂ ⟶ W} (h : IsPullback q₁ q₂ g₁ g₂) (hW : IsAffine Sch(W))
    (hY₁ : IsAffine Sch(Y₁)) (hY₂ : IsAffine Sch(Y₂)) :
    let _ := gammaAlgebra B S hS F hF g₁
    let _ := gammaAlgebra B S hS F hF g₂
    let _ : ∀ X : Over V, Module Γ(Sch(X), ⊤) (N.obj (op X)) := gammaModule B S hS F hF N
    ∀ (e₁ : Γ(Sch(Y₁), ⊤) ⊗[Γ(Sch(W), ⊤)] N.obj (op W) ≃ₗ[Γ(Sch(Y₁), ⊤)] N.obj (op Y₁))
      (_ : ∀ n, e₁ ((1 : Γ(Sch(Y₁), ⊤)) ⊗ₜ n) = N.restrictₛₗ g₁.op n)
      (e₂ : Γ(Sch(Y₂), ⊤) ⊗[Γ(Sch(W), ⊤)] N.obj (op W) ≃ₗ[Γ(Sch(Y₂), ⊤)] N.obj (op Y₂))
      (_ : ∀ n, e₂ ((1 : Γ(Sch(Y₂), ⊤)) ⊗ₜ n) = N.restrictₛₗ g₂.op n),
      ∃ Φ : (Γ(Sch(Y₁), ⊤) ⊗[Γ(Sch(W), ⊤)] Γ(Sch(Y₂), ⊤)) ⊗[Γ(Sch(W), ⊤)] N.obj (op W) →+
          N.obj (op T),
        Function.Injective Φ ∧
          (∀ (b : Γ(Sch(Y₁), ⊤)) (n), N.restrictₛₗ q₁.op (e₁ (b ⊗ₜ n)) =
            Φ ((b ⊗ₜ[Γ(Sch(W), ⊤)] (1 : Γ(Sch(Y₂), ⊤))) ⊗ₜ n)) ∧
          ∀ (b : Γ(Sch(Y₂), ⊤)) (n), N.restrictₛₗ q₂.op (e₂ (b ⊗ₜ n)) =
            Φ (((1 : Γ(Sch(Y₁), ⊤)) ⊗ₜ[Γ(Sch(W), ⊤)] b) ⊗ₜ n) := by
  intro _ _ _ e₁ he₁ e₂ he₂
  let _ := gammaAlgebra B S hS F hF (q₁ ≫ g₁)
  let _ := gammaAlgebra B S hS F hF q₁
  let _ := gammaAlgebra B S hS F hF q₂
  have : IsScalarTower Γ(Sch(W), ⊤) Γ(Sch(Y₁), ⊤) Γ(Sch(T), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      (appTopGamma_comp_apply_of_eq B S hS F q₁.left g₁.left (q₁ ≫ g₁).left rfl c).symm
  have : IsScalarTower Γ(Sch(W), ⊤) Γ(Sch(Y₂), ⊤) Γ(Sch(T), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      (appTopGamma_comp_apply_of_eq B S hS F q₂.left g₂.left (q₁ ≫ g₁).left
        (congrArg (fun m : T ⟶ W ↦ m.left) h.w.symm) c).symm
  have := algebra_isPushout_gamma_of_isPullback B S hS F hF h hW hY₁ hY₂ rfl rfl rfl rfl
  have hT : ∃ e : Γ(Sch(T), ⊤) ⊗[Γ(Sch(W), ⊤)] N.obj (op W) ≃ₗ[Γ(Sch(T), ⊤)] N.obj (op T),
      ∀ n, e ((1 : Γ(Sch(T), ⊤)) ⊗ₜ n) = N.restrictₛₗ (q₁ ≫ g₁).op n :=
    exists_gammaBaseChangeEquiv B S hS F hF κ ι hQ hP a π hπ (q₁ ≫ g₁) hW
      (isAffine_of_isPullback_over B S hS F hF h hW hY₁ hY₂)
  obtain ⟨e, he⟩ := hT
  exact PresheafOfModules.exists_pairBaseChange g₁ g₂ q₁ q₂ h.w Γ(Sch(W), ⊤) Γ(Sch(Y₁), ⊤)
    Γ(Sch(Y₂), ⊤) Γ(Sch(T), ⊤) e₁ he₁ e₂ he₂ e he (fun b u ↦ N.map_smul q₁.op b u)
    (fun b u ↦ N.map_smul q₂.op b u)

include κ ι hQ hP hπ in
/-- A cokernel of presheaves of modules satisfies the sheaf condition for a finite flat covering by
affine charts. -/
theorem isSheafFor_ofArrows_of_isPresheafCokernel_of_fppf {ιi : Type*} [Finite ιi] (W : Over V)
    (hW : IsAffine Sch(W))
      (Y : ιi → Over V) (g : ∀ i, Y i ⟶ W)
    (hY : ∀ i, IsAffine Sch(Y i))
    (hfppf : Presieve.ofArrows (fun i ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S
      hS F).obj (Y i).left))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (g i).left)) ∈
      Scheme.fppfPrecoverage Sch(W)) :
    Presieve.IsSheafFor (N.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{max t u})
      (Presieve.ofArrows Y g) := by
  have : HasPullbacks (Over V) := hasPullbacks_over B S hS F V
  have h := fun i j ↦ IsPullback.of_hasPullback (g i) (g j)
  let _ : ∀ i, Algebra Γ(Sch(W), ⊤) Γ(Sch(Y i), ⊤) := fun i ↦ gammaAlgebra B S hS F hF (g i)
  let _ : ∀ X : Over V, Module Γ(Sch(X), ⊤) (N.obj (op X)) := gammaModule B S hS F hF N
  choose e he using fun i ↦ exists_gammaBaseChangeEquiv B S hS F hF κ ι hQ hP a π hπ (g i) hW (hY i)
  choose Φ hΦ h₁ h₂ using fun i j ↦ exists_pair_gammaBaseChange B S hS F hF κ ι hQ hP a π hπ
    (h i j) hW (hY i) (hY j) (e i) (he i) (e j) (he j)
  obtain ⟨eW, eV, hbijW, honeW, hinjV, hd₀⟩ :=
    PresheafOfModules.exists_amitsurDiff₀_data (N := N) g (fun i j ↦ pullback.fst (g i) (g j))
      (fun i j ↦ pullback.snd (g i) (g j)) Γ(Sch(W), ⊤) (fun i ↦ Γ(Sch(Y i), ⊤))
      (fun i ↦ (e i).toAddEquiv) he Φ hΦ h₁ h₂
  have := faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage B S hS F Y g hW hY hfppf
    fun _ ↦ rfl
  exact PresheafOfModules.isSheafFor_ofArrows_of_amitsurDiff₀ g Γ(Sch(W), ⊤)
    (∀ i, Γ(Sch(Y i), ⊤)) _ _ _ (fun i j ↦ (h i j).w) eW hbijW honeW eV hinjV hd₀

include κ ι hQ hP in
/-- The statement of `isSheafFor_ofArrows_of_isPresheafCokernel_of_fppf` for the cokernel in
presheaves of modules. -/
theorem isSheafFor_ofArrows_cokernel_of_fppf {ιi : Type*} [Finite ιi] (W : Over V)
    (hW : IsAffine Sch(W))
      (Y : ιi → Over V) (g : ∀ i, Y i ⟶ W)
    (hY : ∀ i, IsAffine Sch(Y i))
    (hfppf : Presieve.ofArrows (fun i ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S
      hS F).obj (Y i).left))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (g i).left)) ∈
      Scheme.fppfPrecoverage Sch(W)) :
    Presieve.IsSheafFor
      ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{max t u})
      (Presieve.ofArrows Y g) :=
  isSheafFor_ofArrows_of_isPresheafCokernel_of_fppf B S hS F hF κ ι hQ hP a (cokernel.π a.val)
    (PresheafOfModules.isPresheafCokernel_cokernelπ a.val) W hW Y g hY hfppf

include κ ι hQ hP in
/-- The cokernel in presheaves of modules satisfies the sheaf condition for a finite covering of an
affine chart by affine charts. -/
theorem isSheafFor_cokernel_of_isAffineOver (W : Over V)
    (hW : IsAffine Sch(W)) :
    ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ W),
      (∀ i, IsAffine Sch(Y
        i)) →
      Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W →
        Presieve.IsSheafFor
          ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{max t u})
          (Presieve.ofArrows Y g) :=
  isSheafFor_cokernel_affine_of_isSheafFor_fppf B S hS F hF κ ι hQ hP a W hW
    fun _ Y' g' hY' _ hfp ↦
      isSheafFor_ofArrows_cokernel_of_fppf B S hS F hF κ ι hQ hP a W hW Y' g' hY' hfp


end SheafCondition

/-! ### Surjectivity of a presenting morphism over an object with affine underlying scheme -/

section Presentation

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C}
  {R : Sheaf ((smallEtaleRingedSite B S hS F hF).J.over V) RingCat.{r}}
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{m}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective AddCommGrpCat.{m}]
  {Q P N : SheafOfModules.{m} R} (a : Q ⟶ P) (b : P ⟶ N) [Epi b]
  (hab' : a.val ≫ b.val = 0)

/-- A section of a quotient sheaf of modules lifts to the cokernel of presheaves on a finite
covering by affine charts. -/
theorem exists_finite_affine_ofArrows_lift_cokernelDesc (W : Over V)
    (hW : IsAffine Sch(W))
      (n : N.val.obj (op W)) :
    ∃ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ W),
      (∀ i, IsAffine Sch(Y
        i)) ∧
        Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W ∧
          ∀ i, ∃ s : (cokernel a.val).obj (op (Y i)),
            (cokernel.desc a.val b.val hab').app (op (Y i)) s = N.val.map (g i).op n := by
  have hls := DCAG.SheafOfModules.ImageSubsheaf.isLocallySurjective_of_epi
    (J := (smallEtaleRingedSite B S hS F hF).J.over V) (R := R) b
  obtain ⟨k, Y, g, hYaff, hgS, hgcov, -⟩ :=
    exists_finite_affine_ofArrows_le_over B S hS F hF W hW
      (Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map b.val) n)
      (Presheaf.imageSieve_mem _ ((PresheafOfModules.toPresheaf R.obj).map b.val) (U := op W) n)
  refine ⟨k, Y, g, hYaff, hgcov, fun i ↦ ?_⟩
  obtain ⟨q, hq⟩ := hgS i
  exact ⟨(cokernel.π a.val).app (op (Y i)) q,
    (SheafOfModules.cokernelDesc_app_π_app a b hab' (op (Y i)) q).trans hq⟩

/-- An epimorphism from a sheaf of modules is surjective on the sections over an affine chart if the
cokernel of presheaves is separated and a sheaf for coverings by affine charts. -/
theorem surjective_val_app_of_isSheafFor_affine (W : Over V)
    (hW : IsAffine Sch(W))
    (hloc : ∀ (Z : Over V) (s t : (cokernel a.val).obj (op Z)),
      (cokernel.desc a.val b.val hab').app (op Z) s
          = (cokernel.desc a.val b.val hab').app (op Z) t →
        ∃ T : Sieve Z, T ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z ∧
          ∀ ⦃V : Over V⦄ (f : V ⟶ Z), T f →
            (cokernel a.val).map f.op s = (cokernel a.val).map f.op t)
    (hsheaf : ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ W),
      (∀ i, IsAffine Sch(Y
        i)) →
      Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W →
        Presieve.IsSheafFor
          ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
          (Presieve.ofArrows Y g))
    (hsep : ∀ Z : Over V, IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS
      F).obj Z.left)) →
      ∀ T : Sieve Z, T ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z →
        Presieve.IsSeparatedFor
          ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
          (T : Presieve Z)) :
    Function.Surjective (b.val.app (op W)) := by
  have : HasPullbacks (Over V) := hasPullbacks_over B S hS F V
  refine SheafOfModules.surjective_val_app_of_forall_exists_isSheafFor_arrows a b hab' hloc
    fun n ↦ ?_
  obtain ⟨k, Y, g, hYaff, hgcov, hn⟩ :=
    exists_finite_affine_ofArrows_lift_cokernelDesc B S hS F hF a b hab' W hW n
  exact ⟨Fin k, Y, g, inferInstance, hsheaf k Y g hYaff hgcov, hgcov,
    fun i j T hT ↦ hsep _ (isAffine_pullback B S hS F hF (g i) (g j) hW
      (hYaff i) (hYaff j)) T hT, hn⟩

/-- The statement of `surjective_val_app_of_isSheafFor_affine` with injectivity of restriction in
place of separatedness. -/
theorem surjective_val_app_of_isSheafFor_affine_of_injective_map (W : Over V)
    (hW : IsAffine Sch(W))
    (hloc : ∀ (Z : Over V) (s t : (cokernel a.val).obj (op Z)),
      (cokernel.desc a.val b.val hab').app (op Z) s
          = (cokernel.desc a.val b.val hab').app (op Z) t →
        ∃ T : Sieve Z, T ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z ∧
          ∀ ⦃V : Over V⦄ (f : V ⟶ Z), T f →
            (cokernel a.val).map f.op s = (cokernel a.val).map f.op t)
    (hsheaf : ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ W),
      (∀ i, IsAffine Sch(Y
        i)) →
      Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W →
        Presieve.IsSheafFor
          ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
          (Presieve.ofArrows Y g))
    (hinj : ∀ Z : Over V, IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS
      F).obj Z.left)) →
      ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ Z),
        (∀ i, IsAffine Sch(Y
          i)) →
        Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z →
          Function.Injective fun s : (cokernel a.val).obj (op Z) ↦
            fun i ↦ (cokernel a.val).map (g i).op s) :
    Function.Surjective (b.val.app (op W)) :=
  surjective_val_app_of_isSheafFor_affine B S hS F hF a b hab' W hW hloc hsheaf
    (isSeparatedFor_affine_of_injective_map B S hS F hF
      ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}) hinj)

include hab' in
/-- The quotient map of a presentation is surjective on the sections over an affine chart if the
cokernel of presheaves is a sheaf for coverings by affine charts. -/
theorem surjective_val_app_of_isSheafFor_affine_of_isColimit (hab : a ≫ b = 0)
    (hN : IsColimit (CokernelCofork.ofπ b hab)) (W : Over V)
    (hW : IsAffine Sch(W))
    (hsheaf : ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ W),
      (∀ i, IsAffine Sch(Y
        i)) →
      Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) W →
        Presieve.IsSheafFor
          ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
          (Presieve.ofArrows Y g))
    (hinj : ∀ Z : Over V, IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS
      F).obj Z.left)) →
      ∀ (k : ℕ) (Y : Fin k → Over V) (g : ∀ i, Y i ⟶ Z),
        (∀ i, IsAffine Sch(Y
          i)) →
        Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) Z →
          Function.Injective fun s : (cokernel a.val).obj (op Z) ↦
            fun i ↦ (cokernel a.val).map (g i).op s) :
    Function.Surjective (b.val.app (op W)) :=
  surjective_val_app_of_isSheafFor_affine_of_injective_map B S hS F hF a b hab' W hW
    (SheafOfModules.exists_mem_forall_map_eq_of_cokernelDesc_app_eq a b hab hN hab')
    hsheaf hinj

end Presentation

/-! ### The presenting morphism of a presentation, with no further hypothesis -/

section Target

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C}
  {K I : Type z}
  {Q P : SheafOfModules.{max t u}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)}
  (κ : ∀ _ : K, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ Q)
  (ι : ∀ _ : I, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ P)
  (hQ : IsColimit (Cofan.mk Q κ)) (hP : IsColimit (Cofan.mk P ι))
  (a : Q ⟶ P)
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{max t u}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
    AddCommGrpCat.{max t u}]
  {M : SheafOfModules.{max t u}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)}
  (b : P ⟶ M) [Epi b] (hab' : a.val ≫ b.val = 0)

include κ ι hQ hP hab' in
/-- The quotient map of a presentation is surjective on the sections over an affine chart. -/
theorem surjective_val_app_of_isColimit_of_isAffineOver (hab : a ≫ b = 0)
    (hM : IsColimit (CokernelCofork.ofπ b hab)) (W : Over V)
    (hW : IsAffine Sch(W)) :
    Function.Surjective (b.val.app (op W)) :=
  surjective_val_app_of_isSheafFor_affine_of_isColimit B S hS F hF a b hab' hab hM W hW
    (isSheafFor_cokernel_of_isAffineOver B S hS F hF κ ι hQ hP a W hW)
    (injective_map_cokernel_of_isAffineOver B S hS F hF κ ι hQ hP a)

end Target

end SmallEtale

end AlgebraicGeometry.Space

end
