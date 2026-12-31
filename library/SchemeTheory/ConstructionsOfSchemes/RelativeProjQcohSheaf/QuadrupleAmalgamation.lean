/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadrupleGluesProof.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedChartPullback
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Gluing of classes of quadruples on open coverings

Let `𝒜` be a graded algebra on a scheme `S` and `d` an integer. Quadruples on an open covering of
`T` that are strictly equivalent on the intersections come from a quadruple on `T`. Elements of
`F_d` on an open covering of `T` that agree on the intersections come from an element of `F_d(T)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.exists_quadruple_of_strictlyEquivalentOver`: the
  statement for quadruples over the restrictions of a morphism `T ⟶ S`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.exists_amalgamation_opens`: the statement for
  elements of `F_d`.

## References

* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.SheafOfModules DCAG.AlgebraicGeometry.ModuleHomGlue
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-- The isomorphisms of the inverse images along equal morphisms compose. -/
theorem pullbackCongr_hom_app_trans {X Y : Scheme.{u}} {g₁ g₂ g₃ : X ⟶ Y} (h : g₁ = g₂)
    (h' : g₂ = g₃) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app M ≫
        (Scheme.Modules.pullbackCongr h').hom.app M =
      (Scheme.Modules.pullbackCongr (h.trans h')).hom.app M := by
  subst h
  subst h'
  rw [ModuleHomGlue.pullbackCongr_rfl]
  simp

variable {S : Scheme.{u}}

/-- If the image of an open under an open immersion `g` is `V`, then `V` is contained in the image
of `g`. -/
private theorem le_opensRange_of_image_eq {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {W : X.Opens} {V : Y.Opens} (h : g ''ᵁ W = V) : V ≤ g.opensRange := by
  rw [← h, ← Scheme.Hom.image_top_eq_opensRange]
  exact Scheme.Hom.image_mono _ le_top

/-- For opens `V ⊆ U` of `T`, the restriction to `V` of a morphism `T ⟶ S` is that of its
restriction to `U`. -/
private theorem ι_comp_eq_chartOpenLift_comp {T : Scheme.{u}} (f : T ⟶ S) (U : T.Opens)
    {V : T.Opens} (hV : V ≤ (U.ι).opensRange) :
    V.ι ≫ f = chartOpenLift U.ι hV ≫ U.ι ≫ f := by
  rw [← chartOpenLift_fac U.ι hV]
  exact Category.assoc _ _ _

section Glue

variable {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {T : Scheme.{u}} (f : T ⟶ S) {ι : Type u} (W : ι → T.Opens)
  (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
  (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
    ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
    ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))

/-- The modules glued from quadruples are invertible, since the module of a quadruple is. -/
private instance instIsInvertibleModQuadrupleGlueData (a : ι) :
    DCAG.SheafOfModules.IsInvertible ((W a).toScheme).toRingedSpace.presheaf
      (isSheafStruct (W a).toScheme) ((quadrupleGlueData f W P hP).mod a) :=
  (P a).isInvertible

variable [DCAG.Ample.IsInvertibleModule T (quadrupleGlueData f W P hP).glued]

/-- The components of degree `n` of the maps of `P_i` and `P_j`, as morphisms on `W_i` and `W_j` to
the power of the glued sheaf, agree on the sections over an open contained in `W_i` and `W_j`. -/
private theorem localApp_chartLocalApp_quadrupleGlueData_eq (n : ℤ) (i j : ι)
    (W₁ : ((W i).toScheme).Opens) (W₂ : ((W j).toScheme).Opens) (V : T.Opens)
    (h₁ : (W i).ι ''ᵁ W₁ = V) (h₂ : (W j).ι ''ᵁ W₂ = V) :
    ModuleHomGlue.localApp ((W i).ι) (chartLocalApp f ((W i).ι) A d
        (quadrupleGlueData f W P hP).glued
        ((quadrupleGlueData f W P hP).gluedPullbackIso i) (P i).twisting.app n) h₁ =
      ModuleHomGlue.localApp ((W j).ι) (chartLocalApp f ((W j).ι) A d
        (quadrupleGlueData f W P hP).glued
        ((quadrupleGlueData f W P hP).gluedPullbackIso j) (P j).twisting.app n) h₂ := by
  have hi := le_opensRange_of_image_eq (W i).ι h₁
  have hj := le_opensRange_of_image_eq (W j).ι h₂
  have hb₁ := ι_comp_eq_chartOpenLift_comp f (W i) hi
  have hb₂ := ι_comp_eq_chartOpenLift_comp f (W j) hj
  have hab : chartOpenLift ((W i).ι) hi ≫ (W i).ι = chartOpenLift ((W j).ι) hj ≫ (W j).ι := by
    rw [chartOpenLift_fac, chartOpenLift_fac]
  refine localApp_chartLocalApp_eq f A d (quadrupleGlueData f W P hP).glued
    ((W i).ι) ((W j).ι) (chartOpenLift ((W i).ι) hi) (chartOpenLift_fac _ _)
    (chartOpenLift ((W j).ι) hj) (chartOpenLift_fac _ _)
    hb₁ hb₂ ((quadrupleGlueData f W P hP).gluedPullbackIso i)
    ((quadrupleGlueData f W P hP).gluedPullbackIso j) (P i).twisting (P j).twisting
    (Quadruple.chartWitness f W P hP i j _ _ hab)
    (refineChartIso_trans_chartWitness f W P hP i j (le_inf hi hj)) ?_ n h₁ h₂
      ((Scheme.Hom.image_top_eq_opensRange V.ι).trans (Scheme.Opens.opensRange_ι V))
  intro m
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun z ↦ (Scheme.Modules.pullbackCongr hb₁).hom.app (A.piece (m * d)) ≫ z)
    (Quadruple.twisting_app_comp_congrIso_witnessOver
      (Quadruple.strictlyEquivalentOver_of_common f W P hP i j _ _ hab) m)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun z ↦ z ≫ ((P j).pullback (chartOpenLift ((W j).ι) hj)).twisting.app m)
    (pullbackCongr_hom_app_trans hb₁ _ (A.piece (m * d)))

/-- If the opens `W_i` cover `T`, then there is a morphism from the inverse image of the piece of
degree `n d` of `𝒜` to the `n`-th power of the glued sheaf whose restrictions are the components of
degree `n` of the maps of the `P_i`. -/
private theorem exists_restrictFunctor_map_eq_chartLocalApp (hW : ∀ x : T, ∃ a, x ∈ W a)
    (n : ℤ) :
    ∃ φ : (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (n * d)) ⟶
        (laurent (quadrupleGlueData f W P hP).glued).piece n,
      ∀ a, (Scheme.Modules.restrictFunctor ((W a).ι)).map φ =
        chartLocalApp f ((W a).ι) A d (quadrupleGlueData f W P hP).glued
          ((quadrupleGlueData f W P hP).gluedPullbackIso a) (P a).twisting.app n := by
  obtain ⟨φ, hφ, -⟩ := ModuleHomGlue.existsUnique_hom_of_restrict_cover (fun a ↦ (W a).ι)
    (by simpa only [Scheme.Hom.image_top_eq_opensRange] using iSup_opensRange_ι_eq_top W hW)
    (fun a ↦ chartLocalApp f ((W a).ι) A d (quadrupleGlueData f W P hP).glued
      ((quadrupleGlueData f W P hP).gluedPullbackIso a) (P a).twisting.app n)
    (localApp_chartLocalApp_quadrupleGlueData_eq f W P hP n)
  exact ⟨φ, hφ⟩

end Glue

/-- Let `f : T ⟶ S` be a morphism and `W_i` opens that cover `T`. Quadruples over the restrictions
of `f` to `W_i` that are strictly equivalent on the intersections are strictly equivalent to the
restrictions of a quadruple over `f`. -/
theorem exists_quadruple_of_strictlyEquivalentOver
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    {T : Scheme.{u}} (f : T ⟶ S) {ι : Type u} (W : ι → T.Opens) (hW : ∀ x : T, ∃ a, x ∈ W a)
    (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b)))) :
    ∃ Q : Quadruple f A d, ∀ a, Quadruple.StrictlyEquivalent (Q.pullback (W a).ι) (P a) := by
  have hample := isInvertibleModule_quadrupleGlueData_glued f W hW P hP
  have hg : ⨆ a, ((W a).ι).opensRange = ⊤ := iSup_opensRange_ι_eq_top W hW
  choose app happ using exists_restrictFunctor_map_eq_chartLocalApp f W P hP hW
  let e := fun a ↦ (quadrupleGlueData f W P hP).gluedPullbackIso a
  refine ⟨{ L := (quadrupleGlueData f W P hP).glued
            isInvertible := inferInstance
            twisting :=
              { app := app
                app_mul := fun i j ↦ mul_of_chartLocal_cover (fun a ↦ (W a).ι) hg e
                  (fun a ↦ (P a).twisting) app (fun a n ↦ happ n a) i j
                app_one := one_of_chartLocal_cover (fun a ↦ (W a).ι) hg e
                  (fun a ↦ (P a).twisting) app (fun a n ↦ happ n a) }
            epi_app_one := epi_of_chartLocal_cover (fun a ↦ (W a).ι) hg e
              (fun a ↦ (P a).twisting) app (fun a n ↦ happ n a) 1 fun a ↦ (P a).epi_app_one },
    fun a ↦ ⟨e a, laurentCongrIso (e a), laurentCongrIso_app_one (e a), fun n ↦ ?_⟩⟩
  exact pullbackFamily_congrIso_of_restrictFunctor_map_eq ((W a).ι)
    (e a) app (P a).twisting.app (fun n ↦ happ n a) n

/-- Let the opens `W_i` cover `T`. Elements of `F_d(W_i)` that agree on the intersections are the
restrictions of an element of `F_d(T)`. -/
theorem Fd.exists_amalgamation_opens
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (T : Scheme.{u}) (ι : Type u) (W : ι → T.Opens) (hW : ∀ x : T, ∃ a, x ∈ W a)
    (ξ : ∀ a, Fd A d (W a).toScheme)
    (hcompat : ∀ a b, Fd.pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)) (ξ a) =
      Fd.pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b)) (ξ b)) :
    ∃ t : Fd A d T, ∀ a, Fd.pullback (W a).ι t = ξ a := by
  have hbase : ∀ a b, T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a) ≫ (ξ a).1 =
      T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b) ≫ (ξ b).1 :=
    fun a b ↦ congrArg (fun ζ : Fd A d (W a ⊓ W b).toScheme ↦ ζ.1) (hcompat a b)
  obtain ⟨f, hf, -⟩ :=
    Scheme.existsUnique_hom_of_opens_cover W hW (fun a ↦ (ξ a).1) hbase
  choose P hP using fun a ↦ Fd.exists_rep_of_fst (ξ a) (hf a).symm
  have hoverlap : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))) := fun a b ↦
    ((pullback_mk_eq_pullback_mk_iff_over _ _ _ _).mp
      (by rw [hP a, hP b]; exact hcompat a b)).choose_spec
  obtain ⟨Q, hQ⟩ := exists_quadruple_of_strictlyEquivalentOver f W hW P hoverlap
  refine ⟨Fd.mk f Q, fun a ↦ ?_⟩
  rw [Fd.pullback_mk, ← hP a]
  exact (Fd.mk_eq_mk_iff _ _).mpr (hQ a)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
