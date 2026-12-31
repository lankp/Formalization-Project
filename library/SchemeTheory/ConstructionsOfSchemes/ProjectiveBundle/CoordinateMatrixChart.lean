/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CoordinateMatrix
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.UnitPairChart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ProjectiveBundleBaseChange

/-!
# The projective bundle of the cokernel of a matrix on the projective space

Let $\sigma \colon N \to E$ be a morphism of modules on the projective space over a scheme $S$ that
is given by a two by two matrix $A$ of polynomials in the coordinates, and let $Q$ be its cokernel.
Then $\mathbf{P}(Q)$ is covered by the open subsets $x_j \ne 0$, $l_i \ne 0$, and each of them is
the scheme of solutions of $A(x) l = 0$ with $x_j = 1$ and $l_i = 1$.

## Main definitions

* `DCAG.RelativeProj.bundleChart`: the open subset $x_j \ne 0$, $l_i \ne 0$.

## Main results

* `DCAG.RelativeProj.exists_isOpenImmersion_bundleChart`: the open subset as a scheme.
* `DCAG.RelativeProj.exists_solution_of_range_subset`: the coordinates of a point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

universe u

namespace DCAG.RelativeProj

variable {S T : Scheme.{u}} {I : Type u} [DecidableEq I]
  {N E Q : (projectiveBundle S (freeModule (T := S) I)).Modules} [Q.IsQuasicoherent]

/-- The inclusion of the open subset $x_j \ne 0$ lands in it. -/
theorem range_coordinateOpen_ι (j : I) :
    Set.range (coordinateOpen S j).ι.base ⊆ coordinateOpen S j := by
  rw [Scheme.Opens.range_ι]

/-- A morphism that factors through the open subset $x_j \ne 0$ lands in it. -/
theorem range_comp_coordinateOpen_ι {j : I} (a : T ⟶ (coordinateOpen S j).toScheme) :
    Set.range (a ≫ (coordinateOpen S j).ι).base ⊆ coordinateOpen S j := by
  rintro _ ⟨t, rfl⟩
  exact (a.base t).2

/-- Two morphisms to the open subset $x_j \ne 0$ are equal iff they agree over `S` and in the
coordinates. -/
theorem comp_eq_iff_affineCoordinate_eq {j : I} {T' : Scheme.{u}}
    (g : T ⟶ (coordinateOpen S j).toScheme) (g' : T' ⟶ (coordinateOpen S j).toScheme) (k : T' ⟶ T) :
    k ≫ g = g' ↔
      k ≫ (g ≫ (coordinateOpen S j).ι) ≫ projectiveBundleToBase S _ =
        (g' ≫ (coordinateOpen S j).ι) ≫ projectiveBundleToBase S _ ∧
      ∀ n, k.appTop (affineCoordinate j _ (range_comp_coordinateOpen_ι g) n) =
        affineCoordinate j _ (range_comp_coordinateOpen_ι g') n := by
  have hk (n : I) := affineCoordinate_comp j k _ (range_comp_coordinateOpen_ι g)
    (by rw [← Category.assoc]; exact range_comp_coordinateOpen_ι (k ≫ g)) n
  constructor
  · rintro rfl
    refine ⟨by simp only [Category.assoc], fun n ↦ (hk n).symm.trans ?_⟩
    congr 1
  · rintro ⟨h1, h2⟩
    rw [← cancel_mono (coordinateOpen S j).ι, Category.assoc]
    exact eq_of_affineCoordinate_eq j _ _ (by rw [Category.assoc, h1]) _ _
      fun n ↦ (hk n).trans (h2 n)

variable {σ : N ⟶ E} {A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)} (hA : HasCoordinateMatrix σ A)
  (v : E ⟶ Q) [Epi v] (w : σ ≫ v = 0) (hv : IsColimit (CokernelCofork.ofπ v w)) (j : I)

/-- The restriction of a module to the open subset $x_j \ne 0$. It is an abbreviation, so that the
lemmas on pullbacks apply. -/
abbrev restrictToCoordinateOpen (Q : (projectiveBundle S (freeModule (T := S) I)).Modules) (j : I) :
    (coordinateOpen S j).toScheme.Modules := (Scheme.Modules.pullback (coordinateOpen S j).ι).obj Q

/-- The matrix `A` at the coordinates of the open subset $x_j \ne 0$. It is an abbreviation for a
value of `evalMatrix`. -/
abbrev coordinateMatrix (A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)) (j : I) :
    Matrix (Fin 2) (Fin 2) Γ((coordinateOpen S j).toScheme, ⊤) :=
  evalMatrix A (affineCoordinate j (coordinateOpen S j).ι (range_coordinateOpen_ι j))

/-- The basis of `N` on the open subset $x_j \ne 0$. -/
def coordinateBasisSource : Scheme.unitPair (coordinateOpen S j).toScheme ≅
    restrictToCoordinateOpen N j :=
  (hA j (coordinateOpen S j).ι (range_coordinateOpen_ι j)).choose

/-- The basis of `E` on the open subset $x_j \ne 0$. -/
def coordinateBasisTarget : Scheme.unitPair (coordinateOpen S j).toScheme ≅
    restrictToCoordinateOpen E j :=
  (hA j (coordinateOpen S j).ι (range_coordinateOpen_ι j)).choose_spec.choose

/-- In the two bases the morphism `σ` is the matrix `A`. -/
theorem coordinateBasisSource_comp : (coordinateBasisSource hA j).hom ≫
    (Scheme.Modules.pullback (coordinateOpen S j).ι).map σ =
    Scheme.unitPairMap (coordinateMatrix A j) ≫ (coordinateBasisTarget hA j).hom :=
  (hA j (coordinateOpen S j).ι (range_coordinateOpen_ι j)).choose_spec.choose_spec

/-- The restriction of `Q` to $x_j \ne 0$ as a quotient of $\mathcal{O} \oplus \mathcal{O}$. -/
def coordinateQuotientMap : Scheme.unitPair (coordinateOpen S j).toScheme ⟶
    restrictToCoordinateOpen Q j :=
  (coordinateBasisTarget hA j).hom ≫ (Scheme.Modules.pullback (coordinateOpen S j).ι).map v

/-- The quotient map is an epimorphism. -/
instance epi_coordinateQuotientMap : Epi (coordinateQuotientMap hA v j) := epi_comp _ _

include w in
omit [Q.IsQuasicoherent] [Epi v] in
theorem coordinateMatrix_comp_coordinateQuotientMap : Scheme.unitPairMap (coordinateMatrix A j) ≫
    coordinateQuotientMap hA v j = 0 := by
  rw [coordinateQuotientMap, ← Category.assoc, ← coordinateBasisSource_comp hA j, Category.assoc,
    ← Functor.map_comp, w, Functor.map_zero, comp_zero]

/-- The restriction of `Q` is the cokernel of the matrix. -/
def isColimitCoordinateQuotientMap :
    IsColimit (CokernelCofork.ofπ (coordinateQuotientMap hA v j)
    (coordinateMatrix_comp_coordinateQuotientMap hA v w j)) := by
  let hc := CokernelCofork.mapIsColimit _ hv (Scheme.Modules.pullback (coordinateOpen S j).ι)
  refine CokernelCofork.IsColimit.ofπ' _ _ fun {A'} k hk ↦ ?_
  have h1 : (Scheme.Modules.pullback (coordinateOpen S j).ι).map σ ≫
      (coordinateBasisTarget hA j).inv ≫ k = 0 := by
    rw [← cancel_epi (coordinateBasisSource hA j).hom, ← Category.assoc,
      coordinateBasisSource_comp hA j, Category.assoc, Iso.hom_inv_id_assoc, hk, comp_zero]
  let l := CokernelCofork.IsColimit.desc' hc _ h1
  refine ⟨l.1, ?_⟩
  have h2 : (Scheme.Modules.pullback (coordinateOpen S j).ι).map v ≫ l.1 =
      (coordinateBasisTarget hA j).inv ≫ k := l.2
  rw [coordinateQuotientMap, Category.assoc]
  exact (congrArg _ h2).trans (Iso.hom_inv_id_assoc _ _)

/-- The inclusion of the part of $\mathbf{P}(Q)$ over $x_j \ne 0$. -/
def bundleOverCoordinateOpen (Q : (projectiveBundle S (freeModule (T := S) I)).Modules)
    [Q.IsQuasicoherent] (j : I) :
    projectiveBundle _ (restrictToCoordinateOpen Q j) ⟶ projectiveBundle _ Q :=
  projectiveBundleBaseChange (coordinateOpen S j).ι Q (restrictToCoordinateOpen Q j) (Iso.refl _)

/-- The part of $\mathbf{P}(Q)$ over $x_j \ne 0$ is the preimage. -/
theorem isPullback_bundleOverCoordinateOpen : IsPullback (bundleOverCoordinateOpen Q j)
    (projectiveBundleToBase _ (restrictToCoordinateOpen Q j))
    (projectiveBundleToBase _ Q) (coordinateOpen S j).ι :=
  isPullback_projectiveBundleBaseChange _ _ _ _

/-- The inclusion is an open immersion. -/
instance isOpenImmersion_bundleOverCoordinateOpen :
    IsOpenImmersion (bundleOverCoordinateOpen Q j) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_bundleOverCoordinateOpen (Q :=
  Q) j).flip
    inferInstance

/-- The open subset of $\mathbf{P}(Q)$ on which $x_j$ and the `i`-th generator do not vanish. -/
def bundleChart (i : Fin 2) : (projectiveBundle _ Q).Opens :=
  bundleOverCoordinateOpen Q j ''ᵁ generatorOpen (coordinateQuotientMap hA v j) i

omit [Q.IsQuasicoherent] in
/-- The pullback of the matrix is the matrix at the coordinates of the morphism. -/
theorem appTop_coordinateMatrix (a : T ⟶ (coordinateOpen S j).toScheme) (r n : Fin 2) :
    a.appTop (coordinateMatrix A j r n) =
      evalMatrix A (affineCoordinate j _ (range_comp_coordinateOpen_ι a)) r n := by
  refine (map_evalMatrix a.appTop.hom _ _ _ _).trans ?_
  congr 1
  exact funext fun n ↦ (affineCoordinate_comp j a _ _ _ n).symm

include w in
/-- The coordinates of a point of $\mathbf{P}(Q)$ over $x_j \ne 0$: a nonzero solution of the
relations; the point is in the open subset of each coordinate that is a unit. -/
theorem exists_solution_of_range_subset [Subsingleton T] [Nonempty T] (g : T ⟶ projectiveBundle _ Q)
    (hf : Set.range (g ≫ projectiveBundleToBase _ Q).base ⊆ coordinateOpen S j) :
    ∃ l : Fin 2 → Γ(T, ⊤), (l 0 = 1 ∨ l 1 = 1) ∧
      (∀ i, evalMatrix A (affineCoordinate j (g ≫ projectiveBundleToBase _ Q) hf) i 0 * l 0 +
        evalMatrix A (affineCoordinate j (g ≫ projectiveBundleToBase _ Q) hf) i 1 * l 1 = 0) ∧
      ∀ i, IsUnit (l i) → Set.range g.base ⊆ bundleChart hA v j i := by
  let a : T ⟶ (coordinateOpen S j).toScheme := IsOpenImmersion.lift (coordinateOpen S j).ι
    (g ≫ projectiveBundleToBase _ Q) (by rwa [Scheme.Opens.range_ι])
  have ha : a ≫ (coordinateOpen S j).ι = g ≫ projectiveBundleToBase _ Q :=
    IsOpenImmersion.lift_fac _ _ _
  let b := (isPullback_bundleOverCoordinateOpen (Q := Q) j).lift g a ha.symm
  have hb : b ≫ bundleOverCoordinateOpen Q j = g := IsPullback.lift_fst _ _ _ _
  have hb' : b ≫ projectiveBundleToBase _ (restrictToCoordinateOpen Q j) = a :=
    IsPullback.lift_snd _ _ _ _
  have hc : affineCoordinate j _ (range_comp_coordinateOpen_ι a) =
      affineCoordinate j (g ≫ projectiveBundleToBase _ Q) hf := by
    congr 1
  obtain ⟨l, h1, h2, h3⟩ := exists_solution_of_subsingleton (coordinateQuotientMap hA v j)
    (coordinateMatrix A j) (coordinateMatrix_comp_coordinateQuotientMap hA v w j) b
  refine ⟨l, h1, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have := h2 i
    rwa [hb', appTop_coordinateMatrix, appTop_coordinateMatrix, hc] at this
  · rintro _ ⟨t, rfl⟩
    exact ⟨b.base t, h3 i hi ⟨t, rfl⟩, congrArg (fun f : T ⟶ _ ↦ f.base t) hb⟩

include w hv in
/-- The open subset over $x_j \ne 0$ as a scheme with coordinates that is universal for the
relations. -/
private theorem exists_isOpenImmersion_generatorOpen_coordinateQuotientMap (i : Fin 2)
    (g : T ⟶ (coordinateOpen S j).toScheme) (l : Fin 2 → Γ(T, ⊤)) (hl : l i = 1)
    (h : ∀ r, evalMatrix A (affineCoordinate j _ (range_comp_coordinateOpen_ι g)) r 0 * l 0 +
      evalMatrix A (affineCoordinate j _ (range_comp_coordinateOpen_ι g)) r 1 * l 1 = 0)
    (huniv : ∀ {T' : Scheme.{u}} (s' : T' ⟶ S) (x' : I → Γ(T', ⊤)) (l' : Fin 2 → Γ(T', ⊤)),
      x' j = 1 → l' i = 1 → (∀ r, evalMatrix A x' r 0 * l' 0 + evalMatrix A x' r 1 * l' 1 = 0) →
      ∃! k : T' ⟶ T, k ≫ (g ≫ (coordinateOpen S j).ι) ≫ projectiveBundleToBase S _ = s' ∧
      (∀ n, k.appTop (affineCoordinate j _ (range_comp_coordinateOpen_ι g) n) = x' n) ∧ ∀ n,
      k.appTop (l n) = l' n) :
    ∃ m : T ⟶ projectiveBundle _ (restrictToCoordinateOpen Q j), IsOpenImmersion m ∧
      m ≫ projectiveBundleToBase _ (restrictToCoordinateOpen Q j) = g ∧
      Set.range m.base = generatorOpen (coordinateQuotientMap hA v j) i := by
  refine exists_isOpenImmersion_generatorOpen (coordinateQuotientMap hA v j) (coordinateMatrix A j)
    (coordinateMatrix_comp_coordinateQuotientMap hA v w j)
    (isColimitCoordinateQuotientMap hA v w hv j) i g l hl
    (fun r ↦ by rw [appTop_coordinateMatrix, appTop_coordinateMatrix]; exact h r) ?_
  intro T' g' l' hl' hr'
  obtain ⟨k, ⟨h1, h2, h3⟩, h4⟩ := huniv _ (affineCoordinate j _ (range_comp_coordinateOpen_ι g'))
    l' (affineCoordinate_self j _ _) hl' (fun r ↦ by
      rw [← appTop_coordinateMatrix, ← appTop_coordinateMatrix]
      exact hr' r)
  refine ⟨k, ⟨(comp_eq_iff_affineCoordinate_eq g g' k).mpr ⟨h1, h2⟩, h3⟩, fun k' hk' ↦ h4 k' ?_⟩
  have := (comp_eq_iff_affineCoordinate_eq g g' k').mp hk'.1
  exact ⟨this.1, this.2, hk'.2⟩

include w hv in
/-- **The charts of the projective bundle of the cokernel.** If the scheme `T` over `S` with the
functions `x` and `l` is universal for $A(x)l = 0$, $x_j = 1$ and $l_i = 1$, then `T` is the open
subscheme of $\mathbf{P}(Q)$ where $x_j$ and the `i`-th generator do not vanish, and `x` are its
coordinates. -/
theorem exists_isOpenImmersion_bundleChart (i : Fin 2) (s : T ⟶ S) (x : I → Γ(T, ⊤))
    (l : Fin 2 → Γ(T, ⊤)) (hx : x j = 1) (hl : l i = 1)
    (h : ∀ r, evalMatrix A x r 0 * l 0 + evalMatrix A x r 1 * l 1 = 0)
    (huniv : ∀ {T' : Scheme.{u}} (s' : T' ⟶ S) (x' : I → Γ(T', ⊤)) (l' : Fin 2 → Γ(T', ⊤)),
      x' j = 1 → l' i = 1 → (∀ r, evalMatrix A x' r 0 * l' 0 + evalMatrix A x' r 1 * l' 1 = 0) →
      ∃! k : T' ⟶ T, k ≫ s = s' ∧ (∀ n, k.appTop (x n) = x' n) ∧ ∀ n, k.appTop (l n) = l' n) :
    ∃ (m : T ⟶ projectiveBundle _ Q) (hf : Set.range (m ≫ projectiveBundleToBase _ Q).base ⊆
        coordinateOpen S j), IsOpenImmersion m ∧ Set.range m.base = bundleChart hA v j i ∧
      m ≫ projectiveBundleToBase _ Q ≫ projectiveBundleToBase S _ = s ∧
      ∀ n, affineCoordinate j (m ≫ projectiveBundleToBase _ Q) hf n = x n := by
  obtain ⟨f, hf, rfl, hfx⟩ := exists_affineCoordinate_eq j s x hx
  obtain rfl : affineCoordinate j f hf = x := funext hfx
  obtain ⟨g, rfl⟩ : ∃ g : T ⟶ (coordinateOpen S j).toScheme, g ≫ (coordinateOpen S j).ι = f :=
    ⟨IsOpenImmersion.lift (coordinateOpen S j).ι f (by rwa [Scheme.Opens.range_ι]),
      IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨m, hm, rfl, hmr⟩ := exists_isOpenImmersion_generatorOpen_coordinateQuotientMap hA v w hv
    j i g l hl h huniv
  have hms : (m ≫ bundleOverCoordinateOpen Q j) ≫ projectiveBundleToBase _ Q =
      (m ≫ projectiveBundleToBase _ _) ≫ (coordinateOpen S j).ι := by
    rw [Category.assoc, (isPullback_bundleOverCoordinateOpen (Q := Q) j).w, Category.assoc]
  refine ⟨m ≫ bundleOverCoordinateOpen Q j, hms ▸ hf, inferInstance, ?_, ?_, fun n ↦ ?_⟩
  · rw [bundleChart, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hmr]
    exact (Scheme.Hom.coe_image ..).symm
  · rw [← Category.assoc, hms]
  · congr 1

end DCAG.RelativeProj
