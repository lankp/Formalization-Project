/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/AffineExtensionCore.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.AffineExtensionAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.AffineExtensionSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.Categories.FilteredCardIndex.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteColimits.Basic
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# Modules of finite presentation over a quasi-coherent module on an affine space

Let `X` be an algebraic space with a terminal affine étale chart `T₀`, `Q` a quasi-coherent
`𝒪_X`-module, and `W₁` an affine chart over which the sections of `Q` are finitely presented. Every
global section of `Q` is the image of a section of an `𝒪_X`-module `H` of finite presentation under
a morphism `H ⟶ Q` that is bijective over the affine charts over `W₁`.

The sections of `Q` over `W₁` are the base change of those over `T₀` (Stacks 03DX), so finitely many
elements and relations over `T₀` present them.  They define `H` as the cokernel of a morphism of
finite free modules.

## Main results

* `AlgebraicGeometry.Space.AffineExtension.exists_isFinitePresentation_bijective_of_isTerminal`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.AffineExtension

open DCAG.Sites (freeSectionsMap freeSectionsMap_single)
open DCAG.SheafOfModules.FiniteTypeKernel (sectionsEquivOfTerminal)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The structure sheaf of the small étale site of `X`. -/
local notation "𝓞" =>
  DCAG.SheafOfModules.Tensor.ringSheaf (RingedSite.O (smallEtaleRingedSite B S hS X hX))

/-- Let `ρ : 𝒪^(Rs) ⟶ 𝒪^(Xs)` and `φS : 𝒪^(Xs) ⟶ Q` with `ρ ≫ φS = 0`, given over an affine chart
`W` by relations `v` and elements `z` of `Q(W)`. If `z` generates `Q(W)` and `v` generates the
relations among `z`, then the morphism from the cokernel of `ρ` to `Q` is bijective over `W`. -/
theorem bijective_app_cokernel_desc {Xs Rs : Type u} {Q : Modules.{u, u} B S hS X hX}
    (ρ : SheafOfModules.free (R := 𝓞) Rs ⟶ SheafOfModules.free (R := 𝓞) Xs)
    (φS : SheafOfModules.free (R := 𝓞) Xs ⟶ Q) (hcond : ρ ≫ φS = 0)
    (hF₀qc : (SheafOfModules.free (R := 𝓞) Xs).IsQuasicoherentOnSite)
    (hHqc : (cokernel ρ).IsQuasicoherentOnSite) {W : SmallEtale B S hS X}
    (hW : IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj W))
    (z : Xs → Q.val.obj (op W)) (v : Rs → (Xs →₀ chartRing B S hS X hX W))
    (hφS : ∀ c : Xs →₀ chartRing B S hS X hX W,
      φS.val.app (op W) (freeSectionsMap (R := 𝓞) Xs (op W) c) =
        Finsupp.linearCombination (chartRing B S hS X hX W) z c)
    (hρ : ∀ k : Rs,
      ρ.val.app (op W) (freeSectionsMap (R := 𝓞) Rs (op W) (Finsupp.single k 1)) =
        freeSectionsMap (R := 𝓞) Xs (op W) (v k))
    (hspan : Submodule.span (chartRing B S hS X hX W) (Set.range z) = ⊤)
    (hrel : ∀ c : Xs →₀ chartRing B S hS X hX W,
      Finsupp.linearCombination (chartRing B S hS X hX W) z c = 0 →
        c ∈ Submodule.span (chartRing B S hS X hX W) (Set.range v)) :
    Function.Bijective ((cokernel.desc ρ φS hcond).val.app (op W)) := by
  let Ψ := ((cokernel.π ρ).val.app (op W)).hom ∘ₗ (freeSectionsMap (R := 𝓞) Xs (op W)).hom
  have hΨ (c : Xs →₀ chartRing B S hS X hX W) :
      (cokernel.desc ρ φS hcond).val.app (op W) (Ψ c) =
        Finsupp.linearCombination (chartRing B S hS X hX W) z c :=
    (congrArg (fun f : SheafOfModules.free (R := 𝓞) Xs ⟶ Q ↦
      f.val.app (op W) (freeSectionsMap (R := 𝓞) Xs (op W) c)) (cokernel.π_desc _ _ _)).trans
        (hφS c)
  have hv (k : Rs) : Ψ (v k) = 0 :=
    (congrArg (fun m ↦ (cokernel.π ρ).val.app (op W) m) (hρ k)).symm.trans
      (congrArg (fun f : SheafOfModules.free (R := 𝓞) Rs ⟶ cokernel ρ ↦
        f.val.app (op W) (freeSectionsMap (R := 𝓞) Rs (op W) (Finsupp.single k 1)))
          (cokernel.condition ρ))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨s, rfl⟩ := surjective_val_app_of_epi_of_isQuasicoherentOnSite (cokernel.π ρ)
      inferInstance hF₀qc hHqc W hW t
    obtain ⟨c, rfl⟩ := (bijective_freeSectionsMap_of_isAffine B S hS X hX Xs W hW).2 s
    exact (Submodule.span_le (p := LinearMap.ker Ψ)).2 (Set.range_subset_iff.2 hv)
      (hrel c ((hΨ c).symm.trans ht))
  · intro y
    obtain ⟨c, rfl⟩ :
        y ∈ LinearMap.range (Finsupp.linearCombination (chartRing B S hS X hX W) z) := by
      rw [Finsupp.range_linearCombination, hspan]
      exact Submodule.mem_top
    exact ⟨Ψ c, hΨ c⟩

/-- Let `ρ : 𝒪^(Rs) ⟶ 𝒪^(Xs)` and `φS : 𝒪^(Xs) ⟶ Q` be given over a terminal chart by relations `v`
and elements `z` of `Q`. If `v` consists of relations among `z`, then `ρ ≫ φS = 0`. -/
theorem comp_eq_zero_of_isTerminal {Xs Rs : Type u} {Q : Modules.{u, u} B S hS X hX}
    {T₀ : SmallEtale B S hS X} (hT₀ : IsTerminal T₀)
    (ρ : SheafOfModules.free (R := 𝓞) Rs ⟶ SheafOfModules.free (R := 𝓞) Xs)
    (φS : SheafOfModules.free (R := 𝓞) Xs ⟶ Q)
    (z : Xs → Q.val.obj (op T₀)) (v : Rs → (Xs →₀ chartRing B S hS X hX T₀))
    (hφS : ∀ c : Xs →₀ chartRing B S hS X hX T₀,
      φS.val.app (op T₀) (freeSectionsMap (R := 𝓞) Xs (op T₀) c) =
        Finsupp.linearCombination (chartRing B S hS X hX T₀) z c)
    (hρ : ∀ k : Rs,
      ρ.val.app (op T₀) (freeSectionsMap (R := 𝓞) Rs (op T₀) (Finsupp.single k 1)) =
        freeSectionsMap (R := 𝓞) Xs (op T₀) (v k))
    (hv : ∀ k : Rs, Finsupp.linearCombination (chartRing B S hS X hX T₀) z (v k) = 0) :
    ρ ≫ φS = 0 := by
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := 𝓞) Rs) _ _ fun k ↦ ?_
  refine Eq.trans ?_ comp_zero.symm
  apply Q.unitHomEquiv.injective
  apply (sectionsEquivOfTerminal Q hT₀).injective
  exact (congrArg (fun z ↦ φS.val.app (op T₀) (ρ.val.app (op T₀) z))
    (freeSectionsMap_single (R := 𝓞) Rs (op T₀) k 1).symm).trans
      ((congrArg (φS.val.app (op T₀)) (hρ k)).trans ((hφS _).trans (hv k)))

/-- Generators `y` of the sections of a quasi-coherent module `Q` over an affine chart `V`, and
generators `k` of the relations among them, restrict to generators and relations over every affine
chart over `V`. -/
private theorem span_and_relations_of_hom (Q : Modules.{u, u} B S hS X hX)
    (hQ : Q.IsQuasicoherentOnSite) {V W : SmallEtale B S hS X} (f : W ⟶ V)
    (hV : IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj V))
    (hW : IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj W))
    {ι κ : Type*} (y : ι → Q.val.obj (op V)) (k : κ → (ι →₀ chartRing B S hS X hX V))
    (hspan : Submodule.span (chartRing B S hS X hX V) (Set.range y) = ⊤)
    (hrel : ∀ c : ι →₀ chartRing B S hS X hX V,
      Finsupp.linearCombination (chartRing B S hS X hX V) y c = 0 →
        c ∈ Submodule.span (chartRing B S hS X hX V) (Set.range k)) :
    Submodule.span (chartRing B S hS X hX W)
        (Set.range (α := Q.val.obj (op W)) fun i ↦ Q.val.map f.op (y i)) = ⊤ ∧
      ∀ c : ι →₀ chartRing B S hS X hX W,
        Finsupp.linearCombination (chartRing B S hS X hX W) (M := Q.val.obj (op W))
            (fun i ↦ Q.val.map f.op (y i)) c = 0 →
          c ∈ Submodule.span (chartRing B S hS X hX W) (Set.range fun j ↦
            Finsupp.mapRange (chartRestrict (hF := hX) f) (map_zero _) (k j)) := by
  let := chartAlgebra (hF := hX) f
  let := chartSectionsModule Q f
  have := chartSections_isScalarTower Q f
  have hb := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X hX Q hQ V W hV hW f
  exact ⟨span_range_comp_eq_top (chartRestrictLinear Q f) hb.2 y hspan,
    mem_span_of_linearCombination_eq_zero (chartRestrictLinear Q f) hb.1 y hspan k hrel⟩

/-- Let `T₀` be a terminal affine chart and `Q` a quasi-coherent module whose sections over the
affine chart `W₁` are finitely presented. Every section `x` of `Q` over `T₀` lies in a finite set of
sections with finitely many relations over `T₀` that present `Q` over every affine chart over
`W₁`. -/
theorem exists_finset_generators_relations_of_isTerminal
    {T₀ : SmallEtale B S hS X} (hT₀ : IsTerminal T₀)
    (hT₀a : IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj T₀))
    (Q : Modules.{u, u} B S hS X hX) (hQ : Q.IsQuasicoherentOnSite)
    {W₁ : SmallEtale B S hS X}
    (hW₁ : IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj W₁))
    (hfp : Module.FinitePresentation (chartRing B S hS X hX W₁) (Q.val.obj (op W₁)))
    (x : Q.val.obj (op T₀)) :
    ∃ Xs : Finset (Q.val.obj (op T₀)), x ∈ Xs ∧ ∃ Rs : Finset (Xs →₀ chartRing B S hS X hX T₀),
      (∀ k ∈ Rs, Finsupp.linearCombination (chartRing B S hS X hX T₀)
        (fun i : Xs ↦ (i : Q.val.obj (op T₀))) k = 0) ∧
      ∀ W : SmallEtale B S hS X,
        IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj W) →
          Nonempty (W ⟶ W₁) →
            Submodule.span (chartRing B S hS X hX W)
                (Set.range (α := Q.val.obj (op W))
                  fun i : Xs ↦ Q.val.map (hT₀.from W).op (i : Q.val.obj (op T₀))) = ⊤ ∧
              ∀ c : Xs →₀ chartRing B S hS X hX W,
                Finsupp.linearCombination (chartRing B S hS X hX W) (M := Q.val.obj (op W))
                    (fun i : Xs ↦ Q.val.map (hT₀.from W).op (i : Q.val.obj (op T₀))) c = 0 →
                  c ∈ Submodule.span (chartRing B S hS X hX W) (Set.range fun k : Rs ↦
                    Finsupp.mapRange (chartRestrict (hF := hX) (hT₀.from W)) (map_zero _)
                      (k : Xs →₀ chartRing B S hS X hX T₀)) := by
  let f₁ : W₁ ⟶ T₀ := hT₀.from W₁
  obtain ⟨Xs, hx, Rs, hR, hspan, hrel⟩ := by
    let := chartAlgebra (hF := hX) f₁
    let := chartSectionsModule Q f₁
    have := chartSections_isScalarTower Q f₁
    have := moduleFlat_chartRing_of_isAffine (hF := hX) f₁ hT₀a hW₁
    exact exists_finset_generators_relations (chartRestrictLinear Q f₁)
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X hX Q hQ T₀ W₁ hT₀a hW₁ f₁) x
  refine ⟨Xs, hx, Rs, hR, fun W hW ⟨f⟩ ↦ ?_⟩
  have hfrom : f ≫ f₁ = hT₀.from W := hT₀.hom_ext _ _
  have hmap (i : Xs) : Q.val.map f.op (Q.val.map f₁.op (i : Q.val.obj (op T₀))) =
      Q.val.map (hT₀.from W).op (i : Q.val.obj (op T₀)) :=
    (PresheafOfModules.map_comp_apply Q.val f₁.op f.op _).symm.trans
      (PresheafOfModules.congr_map_apply Q.val (congrArg Quiver.Hom.op hfrom) _)
  have hrestrict (k : Rs) : Finsupp.mapRange (chartRestrict (hF := hX) f) (map_zero _)
      (Finsupp.mapRange (chartRestrict (hF := hX) f₁) (map_zero _)
        (k : Xs →₀ chartRing B S hS X hX T₀)) =
      Finsupp.mapRange (chartRestrict (hF := hX) (hT₀.from W)) (map_zero _)
        (k : Xs →₀ chartRing B S hS X hX T₀) := by
    ext i
    simp only [Finsupp.mapRange_apply, ← hfrom, chartRestrict_comp, RingHom.comp_apply]
  simpa only [hmap, hrestrict] using span_and_relations_of_hom B S hS hX Q hQ f hW₁ hW
    (fun i : Xs ↦ Q.val.map f₁.op (i : Q.val.obj (op T₀)))
    (fun k : Rs ↦ Finsupp.mapRange (chartRestrict (hF := hX) f₁) (map_zero _)
      (k : Xs →₀ chartRing B S hS X hX T₀)) hspan
    fun c hc ↦ (Set.image_eq_range _ _) ▸ hrel c hc

/-- The morphism from a free module to `Q` given by sections `x i` of `Q` over a terminal chart. -/
private def freeHomOfTerminal {T₀ : SmallEtale B S hS X} (hT₀ : IsTerminal T₀)
    (Q : Modules.{u, u} B S hS X hX) {ι : Type u} (x : ι → Q.val.obj (op T₀)) :
    SheafOfModules.free (R := 𝓞) ι ⟶ Q :=
  Q.freeHomEquiv.symm fun i ↦ (sectionsEquivOfTerminal Q hT₀).symm (x i)

/-- The morphism given by sections `x i` over a terminal chart sends a finitely supported family `c`
over a chart `W` to the linear combination of the restrictions of the `x i` to `W`. -/
private theorem freeHomOfTerminal_app {T₀ : SmallEtale B S hS X} (hT₀ : IsTerminal T₀)
    (Q : Modules.{u, u} B S hS X hX) {ι : Type u} (x : ι → Q.val.obj (op T₀))
    (W : SmallEtale B S hS X) (c : ι →₀ chartRing B S hS X hX W) :
    (freeHomOfTerminal B S hS hX hT₀ Q x).val.app (op W) (freeSectionsMap (R := 𝓞) ι (op W) c) =
      Finsupp.linearCombination (chartRing B S hS X hX W) (M := Q.val.obj (op W))
        (fun i ↦ Q.val.map (hT₀.from W).op (x i)) c :=
  freeHomEquiv_symm_app_freeSectionsMap Q _ (op W) c

/-- A relation among sections of `Q` over a chart restricts to a relation among the restrictions. -/
private theorem linearCombination_map_eq_zero (Q : Modules.{u, u} B S hS X hX)
    {V W : SmallEtale B S hS X} (f : W ⟶ V) {ι : Type*} (x : ι → Q.val.obj (op V))
    (c : ι →₀ chartRing B S hS X hX V)
    (hc : Finsupp.linearCombination (chartRing B S hS X hX V) x c = 0) :
    Finsupp.linearCombination (chartRing B S hS X hX W) (M := Q.val.obj (op W))
      (fun i ↦ Q.val.map f.op (x i))
        (Finsupp.mapRange (chartRestrict (hF := hX) f) (map_zero _) c) = 0 := by
  let := chartAlgebra (hF := hX) f
  let := chartSectionsModule Q f
  have := chartSections_isScalarTower Q f
  exact (map_linearCombination (chartRestrictLinear Q f) x c).symm.trans
    ((congrArg (chartRestrictLinear Q f) hc).trans (map_zero _))

/-- Let `T₀` be a terminal affine chart and `Q` a quasi-coherent module whose sections over the
affine chart `W₁` are finitely presented. Every global section `q` of `Q` is the image of a section
of a module `H` of finite presentation under a morphism `H ⟶ Q` that is bijective on the sections
over every affine chart over `W₁`. -/
theorem exists_isFinitePresentation_bijective_of_isTerminal
    {T₀ : SmallEtale B S hS X} (hT₀ : IsTerminal T₀)
    (hT₀a : IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj T₀))
    (Q : Modules.{u, u} B S hS X hX) (hQ : Q.IsQuasicoherentOnSite)
    {W₁ : SmallEtale B S hS X}
    (hW₁ : IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj W₁))
    (hfp : Module.FinitePresentation (chartRing B S hS X hX W₁) (Q.val.obj (op W₁)))
    (q : Q.val.sections) :
    ∃ (H : Modules.{u, u} B S hS X hX) (_ : H.IsFinitePresentation) (ψ : H ⟶ Q)
      (h : H.val.sections), PresheafOfModules.sectionsMap ψ.val h = q ∧
        ∀ W : SmallEtale B S hS X,
          IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj W) →
            Nonempty (W ⟶ W₁) → Function.Bijective (ψ.val.app (op W)) := by
  obtain ⟨Xs, hqX, Rs, hR, hpres⟩ := exists_finset_generators_relations_of_isTerminal
    B S hS hX hT₀ hT₀a Q hQ hW₁ hfp (q.val (op T₀))
  let F₀ := SheafOfModules.free (R := 𝓞) Xs
  let φS : F₀ ⟶ Q := freeHomOfTerminal B S hS hX hT₀ Q fun i : Xs ↦ (i : Q.val.obj (op T₀))
  let ρ : SheafOfModules.free (R := 𝓞) Rs ⟶ F₀ := freeHomOfTerminal B S hS hX hT₀ F₀ fun k : Rs ↦
    freeSectionsMap (R := 𝓞) Xs (op T₀) (k : Xs →₀ chartRing B S hS X hX T₀)
  have hρ (W : SmallEtale B S hS X) (k : Rs) :
      ρ.val.app (op W) (freeSectionsMap (R := 𝓞) Rs (op W) (Finsupp.single k 1)) =
        freeSectionsMap (R := 𝓞) Xs (op W)
          (Finsupp.mapRange (chartRestrict (hF := hX) (hT₀.from W)) (map_zero _)
            (k : Xs →₀ chartRing B S hS X hX T₀)) := by
    refine (freeHomOfTerminal_app B S hS hX hT₀ F₀ _ W _).trans ?_
    refine ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)).trans ?_
    exact map_freeSectionsMap (R := 𝓞) (hT₀.from W).op _
  have hcond : ρ ≫ φS = 0 := comp_eq_zero_of_isTerminal B S hS hX hT₀ ρ φS _ _
    (freeHomOfTerminal_app B S hS hX hT₀ Q _ T₀) (hρ T₀) fun k ↦
      linearCombination_map_eq_zero B S hS hX Q (hT₀.from T₀) _ _ (hR k k.2)
  refine ⟨cokernel ρ, DCAG.SheafOfModules.LocalCokernel.isFinitePresentation_cokernel
      (smallEtaleRingedSite B S hS X hX) ρ, cokernel.desc ρ φS hcond,
    SheafOfModules.sectionsMap (cokernel.π ρ)
      (SheafOfModules.freeSection (⟨q.val (op T₀), hqX⟩ : Xs)), ?_, fun W hW h ↦ ?_⟩
  · change SheafOfModules.sectionsMap (cokernel.π ρ ≫ cokernel.desc ρ φS hcond) _ = q
    rw [cokernel.π_desc]
    exact (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ _).trans
      ((sectionsEquivOfTerminal Q hT₀).symm_apply_apply q)
  · exact bijective_app_cokernel_desc B S hS hX ρ φS hcond
      (DCAG.SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentation F₀)
      (DCAG.SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentation (cokernel ρ)) hW _ _
      (freeHomOfTerminal_app B S hS hX hT₀ Q _ W) (hρ W) (hpres W hW h).1 (hpres W hW h).2

end AlgebraicGeometry.Space.AffineExtension

end
