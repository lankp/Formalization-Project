/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/InverseLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.EssentiallyConstant.ProObject
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.InverseLimit
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact

/-!
# Cohomology of inverse limits of complexes of abelian groups

## Main results

* `isMittagLeffler_of_shortExact`: an extension of Mittag-Leffler systems of abelian groups is
  Mittag-Leffler.
* `isIso_comparisonHomologyLimit_of_isMittagLeffler`: for an inverse system of complexes
  `A_n^{-2} ⟶ A_n^{-1} ⟶ A_n^0 ⟶ A_n^1` such that `(A_n^{-2})` and `(A_n^{-1})` are Mittag-Leffler
  and `(H_n^{-1})` is essentially constant, the cohomology of the limit in degree `0` is the limit
  of the `H_n^0`.

## References

* [Stacks Project, Tag 070E](https://stacks.math.columbia.edu/tag/070E)
-/

@[expose] public section

section

open CategoryTheory CategoryTheory.Limits

universe v w

/-- For morphisms `A ⟶ B ⟶ C` of inverse systems of abelian groups with composition zero, the
short complex of index `i`. -/
@[implicit_reducible, simps]
noncomputable def invSystemShortComplex {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0)
    (i : ℕᵒᵖ) : ShortComplex Ab.{v} :=
  ShortComplex.mk (f.app i) (g.app i) (h i)

/-- The morphism from the short complex of index `i` to that of index `j` given by the transition
maps. -/
@[implicit_reducible, simps]
noncomputable def invSystemShortComplexMap {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) {i j : ℕᵒᵖ} (φ : i ⟶ j) :
    invSystemShortComplex f g h i ⟶ invSystemShortComplex f g h j where
  τ₁ := A.map φ
  τ₂ := B.map φ
  τ₃ := C.map φ
  comm₁₂ := f.naturality φ
  comm₂₃ := g.naturality φ

/-- The morphism of short complexes given by the identity of an index is the identity. -/
@[simp]
lemma invSystemShortComplexMap_id {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) (i : ℕᵒᵖ) :
    invSystemShortComplexMap f g h (𝟙 i) = 𝟙 _ := by
  ext : 1 <;> simp

/-- The morphism of short complexes given by a composition of indices is the composition. -/
@[simp]
lemma invSystemShortComplexMap_comp {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) {i j k : ℕᵒᵖ} (φ : i ⟶ j)
    (ψ : j ⟶ k) :
    invSystemShortComplexMap f g h (φ ≫ ψ) =
      invSystemShortComplexMap f g h φ ≫ invSystemShortComplexMap f g h ψ := by
  ext : 1 <;> simp

/-- The inverse system of the short complexes `A i ⟶ B i ⟶ C i`. -/
@[implicit_reducible, simps]
noncomputable def invSystemShortComplexFunctor {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) :
    ℕᵒᵖ ⥤ ShortComplex Ab.{v} where
  obj i := invSystemShortComplex f g h i
  map φ := invSystemShortComplexMap f g h φ

/-- The short complex `lim A ⟶ lim B ⟶ lim C`. -/
@[implicit_reducible, simps]
noncomputable def limitShortComplexOfInvSystem {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) :
    ShortComplex Ab.{v} :=
  ShortComplex.mk (limMap f) (limMap g) (limit.hom_ext fun j ↦ by simp [h])

/-- The inverse system of the homologies of `A i ⟶ B i ⟶ C i`. -/
@[implicit_reducible]
noncomputable def homologyInvSystem {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) :
    ℕᵒᵖ ⥤ Ab.{v} :=
  invSystemShortComplexFunctor f g h ⋙ ShortComplex.homologyFunctor Ab.{v}

/-- The morphism from `lim A ⟶ lim B ⟶ lim C` to the short complex of index `i` given by the
projections. -/
@[simps]
noncomputable def limitShortComplexπ {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) (i : ℕᵒᵖ) :
    limitShortComplexOfInvSystem f g h ⟶ invSystemShortComplex f g h i where
  τ₁ := limit.π A i
  τ₂ := limit.π B i
  τ₃ := limit.π C i
  comm₁₂ := (limMap_π f i).symm
  comm₂₃ := (limMap_π g i).symm

/-- The cone over the system of short complexes given by `lim A ⟶ lim B ⟶ lim C`. -/
noncomputable def limitShortComplexCone {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) :
    Cone (invSystemShortComplexFunctor f g h) where
  pt := limitShortComplexOfInvSystem f g h
  π :=
    { app := limitShortComplexπ f g h
      naturality _ _ φ := by ext <;> simp }

/-- The morphism from the homology of `lim A ⟶ lim B ⟶ lim C` to the inverse limit of the
homologies. -/
@[ega "0 13.2.3" "special case"]
noncomputable def comparisonHomologyLimit {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0) :
    (limitShortComplexOfInvSystem f g h).homology ⟶
      limit (homologyInvSystem f g h) :=
  limit.lift (homologyInvSystem f g h)
    ((ShortComplex.homologyFunctor Ab.{v}).mapCone (limitShortComplexCone f g h))

/-- An essentially constant inverse system of abelian groups is Mittag-Leffler. -/
lemma isMittagLeffler_of_isEssentiallyConstantPro (F : ℕᵒᵖ ⥤ Ab.{v})
    (h : EssentiallyConstantPro.IsEssentiallyConstantPro F) : (F ⋙ forget Ab).IsMittagLeffler := by
  obtain ⟨c, i, s, hs⟩ := h
  rw [Functor.isMittagLeffler_iff_subset_range_comp]
  intro j
  obtain ⟨k, σ, τ, hτ⟩ := hs.cofinal j
  refine ⟨k, τ, fun l g y ⟨a, ha⟩ ↦ ⟨c.π.app l (s (F.map σ a)), ?_⟩⟩
  have hc := ConcreteCategory.congr_hom (c.w (g ≫ τ)) (s (F.map σ a))
  have hτa := ConcreteCategory.congr_hom hτ a
  simp only [ConcreteCategory.comp_apply] at hc hτa
  simp only [← ha, Functor.comp_map, TypeCat.ofHom_apply]
  rw [hc, hτa]

/-- A quotient of a Mittag-Leffler system of abelian groups is Mittag-Leffler. -/
lemma isMittagLeffler_of_epi {F G : ℕᵒᵖ ⥤ Ab.{v}} (p : F ⟶ G) [Epi p]
    (hF : (F ⋙ forget Ab).IsMittagLeffler) : (G ⋙ forget Ab).IsMittagLeffler :=
  Ab.isMittagLeffler_X₃_of_shortExact _ (ShortComplex.shortExact_mk_kernel_ι p) hF

/-- An extension of Mittag-Leffler systems of abelian groups is Mittag-Leffler. -/
@[ega "0 13.2.1" "(ii), systems over ℕ"]
lemma isMittagLeffler_of_shortExact (S : ShortComplex (ℕᵒᵖ ⥤ Ab.{v})) (hS : S.ShortExact)
    (h₁ : (S.X₁ ⋙ forget Ab).IsMittagLeffler) (h₃ : (S.X₃ ⋙ forget Ab).IsMittagLeffler) :
    (S.X₂ ⋙ forget Ab).IsMittagLeffler := by
  have hsurj (n : ℕᵒᵖ) : Function.Surjective (S.g.app n) :=
    (AddCommGrpCat.epi_iff_surjective _).1 (hS.map_of_exact ((evaluation ℕᵒᵖ Ab.{v}).obj n)).epi_g
  have hex (n : ℕᵒᵖ) (b : S.X₂.obj n) (hb : S.g.app n b = 0) : ∃ a, S.f.app n a = b :=
    (S.map ((evaluation ℕᵒᵖ Ab.{v}).obj n)).ab_exact_iff.1
      (hS.map_of_exact ((evaluation ℕᵒᵖ Ab.{v}).obj n)).exact b hb
  rw [Functor.isMittagLeffler_iff_subset_range_comp] at h₁ h₃ ⊢
  intro j
  obtain ⟨m, f, hf⟩ := h₁ j
  obtain ⟨n, g, hg⟩ := h₃ m
  refine ⟨n, g ≫ f, fun k χ y ⟨b, hb⟩ ↦ ?_⟩
  subst hb
  obtain ⟨c, hc⟩ := hg χ ⟨S.g.app n b, rfl⟩
  obtain ⟨b', rfl⟩ := hsurj k c
  have hc' : S.X₃.map (χ ≫ g) (S.g.app k b') = S.X₃.map g (S.g.app n b) := by simpa using hc
  obtain ⟨a, ha⟩ := hex m (S.X₂.map g b - S.X₂.map (χ ≫ g) b') (by
    rw [map_sub, NatTrans.naturality_apply, NatTrans.naturality_apply, hc', sub_self])
  obtain ⟨a', ha'⟩ := hf (χ ≫ g) ⟨a, rfl⟩
  have ha'' : S.X₁.map (χ ≫ g ≫ f) a' = S.X₁.map f a := by simpa using ha'
  refine ⟨b' + S.f.app k a', ?_⟩
  simp only [Functor.comp_map, TypeCat.ofHom_apply, map_add, ← NatTrans.naturality_apply, ha'']
  rw [NatTrans.naturality_apply, ha, map_sub]
  simp

namespace InverseSystemCycles

variable {A B C : ℕᵒᵖ ⥤ Ab.{v}}
variable (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0)

/-- The inverse system of the cycles. -/
@[implicit_reducible]
noncomputable def cycles : ℕᵒᵖ ⥤ Ab.{v} :=
  invSystemShortComplexFunctor f g h ⋙ ShortComplex.cyclesFunctor Ab.{v}

/-- The inclusion of the cycles into `B`. -/
@[implicit_reducible]
noncomputable def inclusion : cycles f g h ⟶ B where
  app i := (invSystemShortComplex f g h i).iCycles
  naturality _ _ φ := ShortComplex.cyclesMap_i (invSystemShortComplexMap f g h φ)

/-- The morphism from `A` to the cycles. -/
@[implicit_reducible]
noncomputable def toCycles : A ⟶ cycles f g h where
  app i := (invSystemShortComplex f g h i).toCycles
  naturality _ _ φ :=
    (ShortComplex.toCycles_naturality (invSystemShortComplexMap f g h φ)).symm

/-- The projection from the cycles to the homology. -/
@[implicit_reducible]
noncomputable def projection : cycles f g h ⟶ homologyInvSystem f g h where
  app i := (invSystemShortComplex f g h i).homologyπ
  naturality _ _ φ :=
    (ShortComplex.homologyπ_naturality (invSystemShortComplexMap f g h φ)).symm

/-- The composition of the inclusion of the cycles and `g` is zero at the index `i`. -/
lemma inclusion_app_g (i : ℕᵒᵖ) : (inclusion f g h).app i ≫ g.app i = 0 :=
  (invSystemShortComplex f g h i).iCycles_g

/-- The composition of `A i ⟶ Z i` and the inclusion of the cycles is `f` at the index `i`. -/
lemma toCycles_app_inclusion_app (i : ℕᵒᵖ) :
    (toCycles f g h).app i ≫ (inclusion f g h).app i = f.app i :=
  (invSystemShortComplex f g h i).toCycles_i

/-- The composition of `A i ⟶ Z i` and the projection to the homology is zero. -/
lemma toCycles_app_projection_app (i : ℕᵒᵖ) :
    (toCycles f g h).app i ≫ (projection f g h).app i = 0 :=
  (invSystemShortComplex f g h i).toCycles_comp_homologyπ

/-- The inclusion of the cycles is a monomorphism at the index `i`. -/
instance (i : ℕᵒᵖ) : Mono ((inclusion f g h).app i) :=
  inferInstanceAs (Mono (invSystemShortComplex f g h i).iCycles)

/-- The projection to the homology is an epimorphism at the index `i`. -/
instance (i : ℕᵒᵖ) : Epi ((projection f g h).app i) :=
  inferInstanceAs (Epi (invSystemShortComplex f g h i).homologyπ)

/-- The composition of the inclusion of the cycles and `g` is zero. -/
lemma inclusion_g : inclusion f g h ≫ g = 0 := by
  ext i : 2
  rw [NatTrans.comp_app, inclusion_app_g, NatTrans.app_zero]

/-- The composition of `A ⟶ Z` and the inclusion of the cycles is `f`. -/
lemma toCycles_inclusion : toCycles f g h ≫ inclusion f g h = f := by
  ext i : 2
  rw [NatTrans.comp_app, toCycles_app_inclusion_app]

/-- The composition of `A ⟶ Z` and the projection to the homology is zero. -/
lemma toCycles_projection : toCycles f g h ≫ projection f g h = 0 := by
  ext i : 2
  rw [NatTrans.comp_app, toCycles_app_projection_app, NatTrans.app_zero]

/-- If `k ≫ g = 0`, then the same holds at the index `i`. -/
lemma app_comp_g {X : ℕᵒᵖ ⥤ Ab.{v}} (k : X ⟶ B) (hk : k ≫ g = 0) (i : ℕᵒᵖ) :
    k.app i ≫ (invSystemShortComplex f g h i).g = 0 := by
  simpa using NatTrans.congr_app hk i

/-- If the composition of `A ⟶ Z` and `k` is zero, then the same holds at the index `i`. -/
lemma toCycles_app_comp {X : ℕᵒᵖ ⥤ Ab.{v}} (k : cycles f g h ⟶ X)
    (hk : toCycles f g h ≫ k = 0) (i : ℕᵒᵖ) : (toCycles f g h).app i ≫ k.app i = 0 := by
  rw [← NatTrans.comp_app, hk, NatTrans.app_zero]

/-- The morphism to the cycles of index `i` induced by a morphism `k` with `k ≫ g = 0`. -/
noncomputable def liftCyclesApp {X : ℕᵒᵖ ⥤ Ab.{v}} (k : X ⟶ B) (hk : k ≫ g = 0) (i : ℕᵒᵖ) :
    X.obj i ⟶ (cycles f g h).obj i :=
  (invSystemShortComplex f g h i).liftCycles (k.app i) (app_comp_g f g h k hk i)

/-- The morphism `liftCyclesApp k` followed by the inclusion of the cycles is `k`. -/
@[reassoc]
lemma liftCyclesApp_inclusion_app {X : ℕᵒᵖ ⥤ Ab.{v}} (k : X ⟶ B) (hk : k ≫ g = 0)
    (i : ℕᵒᵖ) : liftCyclesApp f g h k hk i ≫ (inclusion f g h).app i = k.app i :=
  (invSystemShortComplex f g h i).liftCycles_i _ _

/-- The cycles are the kernel of `g`. -/
noncomputable def cyclesIsKernel :
    IsLimit (KernelFork.ofι (inclusion f g h) (inclusion_g f g h)) :=
  KernelFork.IsLimit.ofι _ _
    (fun k hk ↦
      { app := liftCyclesApp f g h k hk
        naturality := fun i j φ ↦ by
          rw [← cancel_mono ((inclusion f g h).app j), Category.assoc, Category.assoc,
            liftCyclesApp_inclusion_app, (inclusion f g h).naturality,
            liftCyclesApp_inclusion_app_assoc]
          exact k.naturality φ })
    (fun k hk ↦ by
      ext i : 2
      rw [NatTrans.comp_app]
      exact liftCyclesApp_inclusion_app f g h k hk i)
    (fun k hk l hl ↦ by
      ext i : 2
      rw [← cancel_mono ((inclusion f g h).app i), ← NatTrans.comp_app, hl]
      exact (liftCyclesApp_inclusion_app f g h k hk i).symm)

/-- The morphism from the homology of index `i` induced by a morphism from the cycles that is zero
on `A`. -/
@[implicit_reducible]
noncomputable def descHomologyApp {X : ℕᵒᵖ ⥤ Ab.{v}} (k : cycles f g h ⟶ X)
    (hk : toCycles f g h ≫ k = 0) (i : ℕᵒᵖ) : (homologyInvSystem f g h).obj i ⟶ X.obj i :=
  (invSystemShortComplex f g h i).descHomology (k.app i) (toCycles_app_comp f g h k hk i)

/-- The projection to the homology followed by `descHomologyApp k` is `k`. -/
@[reassoc]
lemma projection_app_descHomologyApp {X : ℕᵒᵖ ⥤ Ab.{v}} (k : cycles f g h ⟶ X)
    (hk : toCycles f g h ≫ k = 0) (i : ℕᵒᵖ) :
    (projection f g h).app i ≫ descHomologyApp f g h k hk i = k.app i :=
  ShortComplex.π_descHomology _ _ _

/-- The morphism from the homology induced by a morphism from the cycles that is zero on `A`. -/
@[implicit_reducible]
noncomputable def descHomology {X : ℕᵒᵖ ⥤ Ab.{v}} (k : cycles f g h ⟶ X)
    (hk : toCycles f g h ≫ k = 0) : homologyInvSystem f g h ⟶ X where
  app := descHomologyApp f g h k hk
  naturality i j φ := by
    rw [← cancel_epi ((projection f g h).app i), ← (projection f g h).naturality_assoc,
      projection_app_descHomologyApp, projection_app_descHomologyApp_assoc]
    exact k.naturality φ

/-- The projection to the homology followed by `descHomology k` is `k`. -/
lemma projection_descHomology {X : ℕᵒᵖ ⥤ Ab.{v}} (k : cycles f g h ⟶ X)
    (hk : toCycles f g h ≫ k = 0) : projection f g h ≫ descHomology f g h k hk = k := by
  ext i : 2
  rw [NatTrans.comp_app]
  exact projection_app_descHomologyApp f g h k hk i

/-- Morphisms from the homology are equal if their compositions with the projection from the
cycles are. -/
lemma projection_hom_ext {X : ℕᵒᵖ ⥤ Ab.{v}} {l l' : homologyInvSystem f g h ⟶ X}
    (hl : projection f g h ≫ l = projection f g h ≫ l') : l = l' := by
  ext i : 2
  rw [← cancel_epi ((projection f g h).app i), ← NatTrans.comp_app, hl, NatTrans.comp_app]

/-- The homology is the cokernel of `A ⟶ Z`. -/
noncomputable def projectionIsCokernel :
    IsColimit (CokernelCofork.ofπ (projection f g h) (toCycles_projection f g h)) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun k hk ↦ descHomology f g h k hk)
    (fun k hk ↦ projection_descHomology f g h k hk)
    (fun k hk _ hl ↦ projection_hom_ext f g h (hl.trans (projection_descHomology f g h k hk).symm))

/-- The inclusion of the cycles is a monomorphism. -/
instance : Mono (inclusion f g h) := NatTrans.mono_of_mono_app _

/-- The projection to the homology is an epimorphism. -/
instance : Epi (projection f g h) := NatTrans.epi_of_epi_app _

/-- The short complex `A ⟶ Z ⟶ H`. -/
@[implicit_reducible, simps]
noncomputable def boundarySC : ShortComplex (ℕᵒᵖ ⥤ Ab.{v}) :=
  ShortComplex.mk (toCycles f g h) (projection f g h) (toCycles_projection f g h)

/-- The second morphism of `A ⟶ Z ⟶ H` is an epimorphism. -/
instance : Epi (boundarySC f g h).g := by
  rw [boundarySC_g]
  infer_instance

/-- The sequence `A ⟶ Z ⟶ H` is exact. -/
lemma boundarySC_exact : (boundarySC f g h).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (projectionIsCokernel f g h)

/-- If `A` is Mittag-Leffler, then the system of the boundaries is Mittag-Leffler. -/
@[ega "0 13.2.4" "partial"]
lemma boundaries_isMittagLeffler (hA : (A ⋙ forget Ab).IsMittagLeffler) :
    (kernel (projection f g h) ⋙ forget Ab).IsMittagLeffler :=
  have := (boundarySC_exact f g h).epi_kernelLift
  isMittagLeffler_of_epi (kernel.lift (boundarySC f g h).g (boundarySC f g h).f
    (boundarySC f g h).zero) hA

/-- The kernel of `A ⟶ Z` is the kernel of `f`. -/
noncomputable def kernelToCyclesIso : kernel (toCycles f g h) ≅ kernel f :=
  (kernelCompMono (toCycles f g h) (inclusion f g h)).symm ≪≫
    kernelIsoOfEq (toCycles_inclusion f g h)

/-- The system of the cycles is isomorphic to the kernel of `g`. -/
noncomputable def cyclesIsoKernel : cycles f g h ≅ kernel g :=
  (cyclesIsKernel f g h).conePointUniqueUpToIso (limit.isLimit _)

end InverseSystemCycles

open InverseSystemCycles

/-- If `(A_n^{-2})` is Mittag-Leffler and `(H_n^{-1})` is essentially constant, then the system of
the cycles `(Z_n^{-1})` is Mittag-Leffler. -/
lemma cycles_isMittagLeffler {A_neg2 A_neg1 A_0 : ℕᵒᵖ ⥤ Ab.{v}}
    (d_neg2 : A_neg2 ⟶ A_neg1) (d_neg1 : A_neg1 ⟶ A_0)
    (h_neg1 : ∀ i, d_neg2.app i ≫ d_neg1.app i = 0)
    (hML_neg2 : (A_neg2 ⋙ forget Ab).IsMittagLeffler)
    (hEC : EssentiallyConstantPro.IsEssentiallyConstantPro
        (homologyInvSystem d_neg2 d_neg1 h_neg1)) :
    (cycles d_neg2 d_neg1 h_neg1 ⋙ forget Ab).IsMittagLeffler :=
  isMittagLeffler_of_shortExact _
    (ShortComplex.shortExact_mk_kernel_ι (projection d_neg2 d_neg1 h_neg1))
    (boundaries_isMittagLeffler d_neg2 d_neg1 h_neg1 hML_neg2)
    (isMittagLeffler_of_isEssentiallyConstantPro _ hEC)

/-- Let `T₁ ⟶ T₂ ⟶ T₃ ⟶ 0` be an exact sequence of inverse systems of abelian groups. If `T₁` and
the kernel of `T₁ ⟶ T₂` are Mittag-Leffler, then the sequence of the inverse limits is exact. -/
lemma limit_exact_of_isMittagLeffler (T : ShortComplex (ℕᵒᵖ ⥤ Ab.{v})) (hT : T.Exact) [Epi T.g]
    (hML : (T.X₁ ⋙ forget Ab).IsMittagLeffler) (hK : (kernel T.f ⋙ forget Ab).IsMittagLeffler) :
    (T.map lim).Exact ∧ Epi (T.map lim).g := by
  let p := kernel.lift T.g T.f T.zero
  have : Epi p := hT.epi_kernelLift
  let e : kernel T.f ≅ kernel p :=
    (kernelIsoOfEq (kernel.lift_ι T.g T.f T.zero)).symm ≪≫ kernelCompMono p (kernel.ι T.g)
  have hU := Ab.shortExact_lim_of_isMittagLeffler _ (ShortComplex.shortExact_mk_kernel_ι p)
    (isMittagLeffler_of_epi e.hom hK)
  have : Epi (limMap p) := hU.epi_g
  have hV := Ab.shortExact_lim_of_isMittagLeffler _ (ShortComplex.shortExact_mk_kernel_ι T.g)
    (isMittagLeffler_of_epi p hML)
  refine ⟨?_, hV.epi_g⟩
  let φ : T.map lim ⟶ (ShortComplex.mk (kernel.ι T.g) T.g (kernel.condition T.g)).map lim :=
    { τ₁ := limMap p
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := limit.hom_ext fun n ↦ by simp [p, ← NatTrans.comp_app] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hV.exact

namespace InverseSystemCycles

variable {A B C : ℕᵒᵖ ⥤ Ab.{v}}
variable (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0)

/-- The morphism from the cycles of `lim A ⟶ lim B ⟶ lim C` to the cycles of index `n`. -/
noncomputable def limitCyclesπ (n : ℕᵒᵖ) :
    (limitShortComplexOfInvSystem f g h).cycles ⟶ (cycles f g h).obj n :=
  ShortComplex.cyclesMap (limitShortComplexπ f g h n)

/-- The morphism `limitCyclesπ n` followed by the inclusion of the cycles is the projection from
`lim B`. -/
lemma limitCyclesπ_inclusion_app (n : ℕᵒᵖ) :
    limitCyclesπ f g h n ≫ (inclusion f g h).app n =
      (limitShortComplexOfInvSystem f g h).iCycles ≫ limit.π B n :=
  ShortComplex.cyclesMap_i _

/-- The components of the morphism `comparisonHomologyLimit` on the class of a cycle are the
classes of its components. -/
lemma limitShortComplex_homologyπ_comparisonHomologyLimit_π (n : ℕᵒᵖ) :
    (limitShortComplexOfInvSystem f g h).homologyπ ≫ comparisonHomologyLimit f g h ≫
      limit.π (homologyInvSystem f g h) n =
      limitCyclesπ f g h n ≫ (projection f g h).app n :=
  (congrArg ((limitShortComplexOfInvSystem f g h).homologyπ ≫ ·) (limit.lift_π _ n)).trans
    (ShortComplex.homologyπ_naturality _)

/-- The composition of `lim Z ⟶ lim B` and `lim B ⟶ lim C` is zero. -/
lemma limMap_inclusion_g :
    limMap (inclusion f g h) ≫ (limitShortComplexOfInvSystem f g h).g = 0 := by
  rw [limitShortComplexOfInvSystem_g, limMap_eq, limMap_eq, ← Functor.map_comp, inclusion_g,
    Functor.map_zero]

/-- The inverse limit of the cycles is the kernel of `lim B ⟶ lim C`. -/
noncomputable def limitCyclesIsKernel :
    IsLimit (KernelFork.ofι (limMap (inclusion f g h)) (limMap_inclusion_g f g h)) :=
  isLimitForkMapOfIsLimit' lim _ (cyclesIsKernel f g h)

/-- The morphism `lim A ⟶ lim Z` induced by `lim A ⟶ lim B` is the limit of the morphisms
`A i ⟶ Z i`. -/
lemma limitCyclesIsKernel_lift :
    (limitCyclesIsKernel f g h).lift
        (KernelFork.ofι _ (limitShortComplexOfInvSystem f g h).zero) =
      limMap (toCycles f g h) :=
  Fork.IsLimit.hom_ext (limitCyclesIsKernel f g h) (by
    rw [Fork.IsLimit.lift_ι]
    exact limit.hom_ext fun n ↦ by simp [toCycles_app_inclusion_app])

/-- If `A` and the kernel of `A ⟶ Z` are Mittag-Leffler, then the inverse limits of the cycles and
of the homologies are the cycles and the homology of `lim A ⟶ lim B ⟶ lim C`. -/
@[implicit_reducible, simps K H i π]
noncomputable def limitLeftHomologyData (hA : (A ⋙ forget Ab).IsMittagLeffler)
    (hK : (kernel (toCycles f g h) ⋙ forget Ab).IsMittagLeffler) :
    (limitShortComplexOfInvSystem f g h).LeftHomologyData where
  K := limit (cycles f g h)
  H := limit (homologyInvSystem f g h)
  i := limMap (inclusion f g h)
  π := limMap (projection f g h)
  wi := limMap_inclusion_g f g h
  hi := limitCyclesIsKernel f g h
  wπ := by
    rw [limitCyclesIsKernel_lift, limMap_eq (toCycles f g h), limMap_eq (projection f g h),
      ← Functor.map_comp, toCycles_projection, Functor.map_zero]
  hπ :=
    have hT := limit_exact_of_isMittagLeffler (boundarySC f g h) (boundarySC_exact f g h) hA hK
    have := hT.2
    CokernelCofork.IsColimit.ofπ _ _
      (fun k hk ↦ hT.1.desc k (by rwa [limitCyclesIsKernel_lift] at hk))
      (fun k hk ↦ hT.1.g_desc k _)
      (fun k hk _ hl ↦ (cancel_epi ((boundarySC f g h).map lim).g).1
        (hl.trans (hT.1.g_desc k _).symm))

/-- The isomorphism of the cycles of `lim A ⟶ lim B ⟶ lim C` with `lim Z` has the components
`limitCyclesπ n`. -/
lemma limitLeftHomologyData_cyclesIso_hom_π (hA : (A ⋙ forget Ab).IsMittagLeffler)
    (hK : (kernel (toCycles f g h) ⋙ forget Ab).IsMittagLeffler) (n : ℕᵒᵖ) :
    (limitLeftHomologyData f g h hA hK).cyclesIso.hom ≫ limit.π (cycles f g h) n =
      limitCyclesπ f g h n := by
  rw [← cancel_mono ((inclusion f g h).app n), Category.assoc, ← limMap_π, ← Category.assoc,
    ← limitLeftHomologyData_i f g h hA hK, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
    limitCyclesπ_inclusion_app]

/-- The isomorphism of the homology given by `limitLeftHomologyData` is `comparisonHomologyLimit`.
-/
lemma limitLeftHomologyData_homologyIso_hom (hA : (A ⋙ forget Ab).IsMittagLeffler)
    (hK : (kernel (toCycles f g h) ⋙ forget Ab).IsMittagLeffler) :
    (limitLeftHomologyData f g h hA hK).homologyIso.hom = comparisonHomologyLimit f g h := by
  apply (cancel_epi (limitShortComplexOfInvSystem f g h).homologyπ).1
  refine limit.hom_ext fun n ↦ ?_
  rw [Category.assoc, Category.assoc, limitShortComplex_homologyπ_comparisonHomologyLimit_π,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
    limitLeftHomologyData_π, limMap_π, ← Category.assoc,
    limitLeftHomologyData_cyclesIso_hom_π]

end InverseSystemCycles

/-- If `A` and the kernel of `A ⟶ Z` are Mittag-Leffler, then the homology of
`lim A ⟶ lim B ⟶ lim C` is the inverse limit of the homologies. -/
lemma comparisonHomologyLimit_isIso_of_isMittagLeffler {A B C : ℕᵒᵖ ⥤ Ab.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0)
    (hA : (A ⋙ forget Ab).IsMittagLeffler)
    (hK : (kernel (toCycles f g h) ⋙ forget Ab).IsMittagLeffler) :
    IsIso (comparisonHomologyLimit f g h) := by
  rw [← limitLeftHomologyData_homologyIso_hom f g h hA hK]
  infer_instance

/-- Let `A_n^{-2} ⟶ A_n^{-1} ⟶ A_n^0 ⟶ A_n^1` be an inverse system of complexes of abelian groups.
If `(A_n^{-2})` and `(A_n^{-1})` are Mittag-Leffler and `(H_n^{-1})` is essentially constant, then
the cohomology of the limit in degree `0` is the inverse limit of the `H_n^0`. -/
@[stacks 070E, ega "0 13.2.3" "special case"]
theorem isIso_comparisonHomologyLimit_of_isMittagLeffler
    (A_neg2 A_neg1 A_0 A_1 : ℕᵒᵖ ⥤ Ab.{v})
    (d_neg2 : A_neg2 ⟶ A_neg1) (d_neg1 : A_neg1 ⟶ A_0) (d_0 : A_0 ⟶ A_1)
    (h_neg1 : ∀ i, d_neg2.app i ≫ d_neg1.app i = 0)
    (h_0 : ∀ i, d_neg1.app i ≫ d_0.app i = 0)
    (hML_neg2 : (A_neg2 ⋙ forget Ab).IsMittagLeffler)
    (hML_neg1 : (A_neg1 ⋙ forget Ab).IsMittagLeffler)
    (hEC : EssentiallyConstantPro.IsEssentiallyConstantPro
      (homologyInvSystem d_neg2 d_neg1 h_neg1)) :
    IsIso (comparisonHomologyLimit d_neg1 d_0 h_0) := by
  have hZ := cycles_isMittagLeffler d_neg2 d_neg1 h_neg1 hML_neg2 hEC
  exact comparisonHomologyLimit_isIso_of_isMittagLeffler d_neg1 d_0 h_0 hML_neg1
    (isMittagLeffler_of_epi ((cyclesIsoKernel d_neg2 d_neg1 h_neg1) ≪≫
      (kernelToCyclesIso d_neg1 d_0 h_0).symm).hom hZ)

end
