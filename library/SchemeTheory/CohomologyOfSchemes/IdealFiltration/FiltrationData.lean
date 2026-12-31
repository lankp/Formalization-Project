/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealFiltration/FiltrationData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.SubobjectChains
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericIdealPushforward

/-!
# Filtrations with nonzero ideals of integral closed subschemes

Let `X` be a scheme.

## Main definitions

* `DCAG.AlgebraicGeometry.CoherentDevissage.HasIntegralFiltration`: a module has a finite filtration
  whose successive quotients are direct images of nonzero coherent ideals of integral closed
  subschemes.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissage.HasIntegralFiltration.of_shortExact`: the middle term of
  a short exact sequence has such a filtration if the outer terms have one.
* `DCAG.AlgebraicGeometry.CoherentDevissage.HasIntegralFiltration.sigma`: so has a finite sum of
  copies of a module that has one.

## References

* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.DevissageNoetherian (isClosed_supp_of_isCoherent
  isZero_of_supp_eq_empty)
open DCAG.AlgebraicGeometry.RegularIdealSheaf (kernelSubmodule definingIdealOfHom
  mem_definingIdealOfHom)
open DCAG.SheafOfModules.OnSpace (sheafHom)

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

/-! ### Supports -/

/-- If the support of a coherent module is contained in a closed subset and does not contain its
generic point, then the inclusion is strict. -/
theorem supp_ssubset_of_genericPoint_notMem {X : Scheme.{u}}
    (F : X.Modules) [F.IsCoherent] {T : Set X} {ξ : X}
    (hξ : IsGenericPoint ξ T)
    (hFT : SheafOfModules.supp F ⊆ T)
    (hξF : ξ ∉ SheafOfModules.supp F) :
    SheafOfModules.supp F ⊂ T :=
  ⟨hFT, fun heq => hξF ((hξ.mem_closed_set_iff (isClosed_supp_of_isCoherent F inferInstance)).2
    heq)⟩

/-- The image of the generic point of an integral closed subscheme is the generic point of its
image. -/
theorem isGenericPoint_range_of_isClosedImmersion {X Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] {η : Z}
    (hη : IsGenericPoint η (Set.univ : Set Z)) :
    IsGenericPoint (i η) (Set.range i) := by
  simpa [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] using
    hη.image i.continuous

/-! ### Filtrations -/

variable {X : Scheme.{u}}

/-- Let `V` and `W` be submodules of `F`.  Then `V ≤ W`, and the quotient is the direct image of a
nonzero coherent ideal of an integral closed subscheme. -/
def IsIntegralIdealStep {F : X.Modules} (V W : Subobject F) : Prop :=
  ∃ h : V ≤ W, ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (_ : IsClosedImmersion i) (_ : IsIntegral Z)
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
    I.toSheafOfModules.IsCoherent ∧ ¬ IsZero I.toSheafOfModules ∧
      Nonempty (cokernel (Subobject.ofLE V W h) ≅
        (Scheme.Modules.pushforward i).obj I.toSheafOfModules)

/-- There is a finite chain of submodules from `⊥` to `⊤` whose successive quotients are direct
images of nonzero coherent ideals of integral closed subschemes. -/
def HasIntegralFiltration (F : X.Modules) : Prop :=
  Relation.ReflTransGen (IsIntegralIdealStep (F := F)) ⊥ ⊤

/-- The image of a step under a monomorphism is a step. -/
theorem IsIntegralIdealStep.map {F G : X.Modules} (f : F ⟶ G) [Mono f] {V W : Subobject F}
    (h : IsIntegralIdealStep V W) :
    IsIntegralIdealStep ((Subobject.map f).obj V) ((Subobject.map f).obj W) := by
  obtain ⟨h, Z, i, hi, hZ, I, hI, hn, ⟨e⟩⟩ := h
  exact ⟨(Subobject.map f).monotone h, Z, i, hi, hZ, I, hI, hn, ⟨cokernelMapIso f V W h ≪≫ e⟩⟩

/-- The inverse image of a step under an epimorphism is a step. -/
theorem IsIntegralIdealStep.pullback {F G : X.Modules} (q : F ⟶ G) [Epi q] {V W : Subobject G}
    (h : IsIntegralIdealStep V W) :
    IsIntegralIdealStep ((Subobject.pullback q).obj V) ((Subobject.pullback q).obj W) := by
  obtain ⟨h, Z, i, hi, hZ, I, hI, hn, ⟨e⟩⟩ := h
  exact ⟨(Subobject.pullback q).monotone h, Z, i, hi, hZ, I, hI, hn,
    ⟨cokernelPullbackIso q V W h ≪≫ e⟩⟩

/-- The members of a chain of steps from `⊥` are coherent. -/
theorem isCoherent_of_chain [IsNoetherian X] {F : X.Modules} {V : Subobject F}
    (h : Relation.ReflTransGen IsIntegralIdealStep ⊥ V) : (V : X.Modules).IsCoherent := by
  induction h with
  | refl => exact isCoherent_of_isZero ((isZero_zero _).of_iso Subobject.botCoeIsoZero)
  | @tail V W _ h ih =>
    obtain ⟨h, Z, i, _, _, I, hI, -, ⟨e⟩⟩ := h
    have : I.toSheafOfModules.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent _
    have hQ : ((Scheme.Modules.pushforward i).obj I.toSheafOfModules).IsCoherent :=
      FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i _
    exact DCAG.SheafOfModules.isCoherent_X₂_of_shortExact
      (shortExact_cokernel (Subobject.ofLE V W h)) ih (@isCoherent_of_iso _ _ _ _ _ e hQ)

namespace HasIntegralFiltration

/-- A module isomorphic to the direct image of a nonzero coherent ideal of an integral closed
subscheme has a filtration of length one. -/
theorem single {F : X.Modules} {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule) (hI : I.toSheafOfModules.IsCoherent)
    (hn : ¬ IsZero I.toSheafOfModules)
    (e : F ≅ (Scheme.Modules.pushforward i).obj I.toSheafOfModules) : HasIntegralFiltration F := by
  refine Relation.ReflTransGen.single
    ⟨bot_le, Z, i, inferInstance, inferInstance, I, hI, hn, ⟨?_ ≪≫ e⟩⟩
  exact cokernelIsoOfEq (zero_of_source_iso_zero _ Subobject.botCoeIsoZero) ≪≫
    cokernelZeroIsoTarget ≪≫ asIso (⊤ : Subobject F).arrow

/-- A zero module has a filtration of length zero. -/
theorem of_isZero {F : X.Modules} (hF : IsZero F) : HasIntegralFiltration F := by
  have := Subobject.subsingleton_of_isZero hF
  rw [HasIntegralFiltration, Subsingleton.elim (⊥ : Subobject F) ⊤]

/-- The middle term of a short exact sequence has a filtration if the outer terms have. -/
theorem of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : HasIntegralFiltration S.X₁) (h₃ : HasIntegralFiltration S.X₃) :
    HasIntegralFiltration S.X₂ := by
  have := hS.mono_f
  have := hS.epi_g
  have h₁ : Relation.ReflTransGen IsIntegralIdealStep _ _ :=
    h₁.lift (Subobject.map S.f).obj fun _ _ h => h.map S.f
  have h₃ : Relation.ReflTransGen IsIntegralIdealStep _ _ :=
    h₃.lift (Subobject.pullback S.g).obj fun _ _ h => h.pullback S.g
  rw [Subobject.map_bot, map_top_eq_kernelSubobject S hS hS.mono_f, ← Subobject.pullback_bot] at h₁
  rw [Subobject.pullback_top] at h₃
  exact h₁.trans h₃

/-- A module isomorphic to a module with a filtration has a filtration. -/
theorem of_iso {F G : X.Modules} (e : F ≅ G) (h : HasIntegralFiltration F) :
    HasIntegralFiltration G := by
  have h : Relation.ReflTransGen IsIntegralIdealStep _ _ :=
    h.lift (Subobject.map e.hom).obj fun _ _ h => h.map e.hom
  rwa [Subobject.map_bot, Subobject.map_top, Subobject.mk_eq_top_of_isIso] at h

/-- A module has a filtration if a submodule and the quotient have. -/
theorem of_mono {A F : X.Modules} (f : A ⟶ F) [Mono f] (hA : HasIntegralFiltration A)
    (hQ : HasIntegralFiltration (cokernel f)) : HasIntegralFiltration F :=
  of_shortExact (shortExact_cokernel f) hA hQ

/-- A finite coproduct of copies of a module with a filtration has a filtration. -/
theorem sigma {P : X.Modules} (h : HasIntegralFiltration P) (n : ℕ) :
    HasIntegralFiltration (∐ fun _ : Fin n => P) := by
  induction n with
  | zero => exact of_isZero ((IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun j => j.elim0))
  | succ n ih =>
    exact of_iso (coproductFinSuccIso P n ≪≫ (biprod.isoCoprod _ P).symm).symm
      (of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct _ P).shortExact ih h)

/-- Let `F` be a coherent module with support in the image `T` of an integral closed subscheme whose
stalk at the generic point is annihilated by the maximal ideal.  If the coherent modules with
support strictly in `T` have filtrations, then so does `F`. -/
theorem of_stalkKilledByMaximalIdeal {Z : Scheme.{u}} [IsNoetherian X] (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z))
    (T : Set X) (hT : Set.range i = T)
    (ih : ∀ G : X.Modules, G.IsCoherent → SheafOfModules.supp G ⊂ T → HasIntegralFiltration G)
    (F : X.Modules) [F.IsCoherent] (hF : SheafOfModules.supp F ⊆ T)
    (ha : DCAG.ClosedImmersion.StalkKilledByMaximalIdeal F (i ξ)) : HasIntegralFiltration F := by
  obtain ⟨r, I, hI, hM, φ, hφ, U, hxU, hU⟩ :=
    DCAG.ClosedImmersion.exists_idealCoproduct_pushforward_mono_isIso_near_genericPoint
      i ξ hξ F ha
  have hc : (cokernel φ).IsCoherent := DCAG.SheafOfModules.isCoherent_cokernel φ
  refine of_mono φ (of_iso (PreservesCoproduct.iso (Scheme.Modules.pushforward i)
    (fun _ : Fin r => I.toSheafOfModules)).symm (sigma ?_ r)) (ih _ hc
      (supp_ssubset_of_genericPoint_notMem (cokernel φ)
        (hT ▸ isGenericPoint_range_of_isClosedImmersion i hξ)
        ((supp_subset_of_epi (cokernel.π φ)).trans hF)
        (notMem_supp_cokernel_of_isIso_restrict φ U (i ξ) hxU)))
  by_cases hn : IsZero I.toSheafOfModules
  · exact of_isZero (Functor.map_isZero _ hn)
  · exact single i I hI hn (Iso.refl _)

end HasIntegralFiltration

end DCAG.AlgebraicGeometry.CoherentDevissage

end

end
