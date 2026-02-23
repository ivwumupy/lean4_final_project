/-
This is a project for AI for Formal Proof Winter Camp, Qiuzhen College, 2026.
The author is Tiancheng Chu, from Group 4.
The project has not been completed yet. The author will complete it in a few days.
-/
import Mathlib

/- (1) Binary Golay Code -/

/-!
# Binary Golay code (formalization scaffold)

We work over `GF(2) = ZMod 2` and model length-24 binary words as `Fin 24 → ZMod 2`.

Following the book definition: a binary (12,24)-code is called a (binary) Golay code if it is
doubly even, self-dual, and has minimal weight 8.

This file provides:
* a Hamming weight for vectors;
* the standard bilinear form `⟪x,y⟫ = ∑ i, x i * y i`;
* a predicate `IsExtendedBinaryGolayCode` on submodules of `V = (Fin 24 → ZMod 2)`.

No explicit construction of the Golay code is attempted here; instead we formalize the *spec*.
-/

open scoped BigOperators

namespace Golay

/-- The binary field `GF(2)` as `ZMod 2`. -/
abbrev 𝔽₂ : Type := ZMod 2

/-- Length-24 binary words as functions `Fin 24 → 𝔽₂`. -/
abbrev V24 : Type := Fin 24 → 𝔽₂

/-- Message space (12-bit). -/
abbrev Msg : Type := Fin 12 → 𝔽₂

section Weight

/-- Hamming weight: number of nonzero coordinates. -/
def weight (v : V24) : Nat :=
  (Finset.univ.filter (fun i : Fin 24 => v i ≠ 0)).card

@[simp] lemma weight_zero : weight (0 : V24) = 0 := by
  classical
  simp [weight]

/-- The support as a finset of coordinates. -/
def support (v : V24) : Finset (Fin 24) :=
  Finset.univ.filter (fun i : Fin 24 => v i ≠ 0)

@[simp] lemma support_def (v : V24) :
    support v = Finset.univ.filter (fun i : Fin 24 => v i ≠ 0) := rfl

@[simp] lemma weight_eq_card_support (v : V24) : weight v = (support v).card := rfl

end Weight

section Bilin

/--
The standard bilinear form on `V24`: `b x y = ∑ i, x i * y i` over `𝔽₂`.

This matches the “orthonormal basis” bilinear form used in the book (with respect to the
standard coordinate basis). -/
def stdBilin : LinearMap.BilinForm 𝔽₂ V24 :=
by
  classical
  -- `BilinForm R M := M →ₗ[R] M →ₗ[R] R`
  refine LinearMap.mk₂ (R := 𝔽₂) (M := V24)
    (fun x y => ∑ i : Fin 24, x i * y i) ?map_add_left ?map_smul_left ?map_add_right ?map_smul_right
  · -- add in the left argument
    intro x₁ x₂ y
    have h :
        (fun i : Fin 24 => (x₁ i + x₂ i) * y i)
          = (fun i : Fin 24 => x₁ i * y i + x₂ i * y i) := by
      funext i
      simp [add_mul]
    -- now sum distributes over addition
    simp [h, Finset.sum_add_distrib]
  · -- smul in the left argument
    intro a x y
    -- In `ZMod 2`, scalar multiplication is multiplication
    have h :
        (fun i : Fin 24 => (a • x) i * y i) = (fun i : Fin 24 => a * (x i * y i)) := by
      funext i
      -- `(a • x) i = a * x i` for `Pi`-modules over semirings
      simp [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_comm]
    -- turn the RHS into `a * ∑ i, x i * y i`
    calc
      (∑ i : Fin 24, (a • x) i * y i)
          = ∑ i : Fin 24, a * (x i * y i) := by simp [mul_assoc]
      _ = a * ∑ i : Fin 24, (x i * y i) := by
            -- `Finset.mul_sum` gives `a * ∑ f = ∑ (a * f)`
            simp [Finset.mul_sum]
  · -- add in the right argument
    intro x y₁ y₂
    have h :
        (fun i : Fin 24 => x i * (y₁ i + y₂ i))
          = (fun i : Fin 24 => x i * y₁ i + x i * y₂ i) := by
      funext i
      simp [mul_add]
    simp [h, Finset.sum_add_distrib]
  · -- smul in the right argument
    intro a x y
    have h :
        (fun i : Fin 24 => x i * (a • y) i) = (fun i : Fin 24 => a * (x i * y i)) := by
      funext i
      simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    calc
      (∑ i : Fin 24, x i * (a • y) i)
          = ∑ i : Fin 24, a * (x i * y i) := by simp [mul_left_comm]
      _ = a * ∑ i : Fin 24, (x i * y i) := by
            simp [Finset.mul_sum]

/-- Orthogonal complement of a submodule w.r.t. `stdBilin`. -/
abbrev orth (C : Submodule 𝔽₂ V24) : Submodule 𝔽₂ V24 :=
  stdBilin.orthogonal C

end Bilin

section Predicates

/-- “Even code”: all codewords have even Hamming weight. -/
def IsEven (C : Submodule 𝔽₂ V24) : Prop :=
  ∀ c : V24, c ∈ C → weight c % 2 = 0

/-- “Doubly even code”: all codewords have Hamming weight divisible by 4. -/
def IsDoublyEven (C : Submodule 𝔽₂ V24) : Prop :=
  ∀ c : V24, c ∈ C → weight c % 4 = 0

lemma doublyEven_implies_even {C : Submodule 𝔽₂ V24} (h : IsDoublyEven C) : IsEven C := by
  intro c hc
  have : weight c % 4 = 0 := h c hc
  -- if n % 4 = 0 then n % 2 = 0
  -- use `Nat.dvd_of_modEq_zero` + divisibility
  have h4 : 4 ∣ weight c := Nat.dvd_of_mod_eq_zero this
  have h2 : 2 ∣ weight c := by
    exact dvd_trans (by decide : 2 ∣ 4) h4
  exact Nat.mod_eq_zero_of_dvd h2

/--
Lower-bound version of “minimal weight is 8”:
every nonzero codeword has weight at least 8.
-/
def MinWeightAtLeast (C : Submodule 𝔽₂ V24) (d : Nat) : Prop :=
  ∀ c : V24, c ∈ C → c ≠ 0 → d ≤ weight c

/-- Self-duality with respect to the standard bilinear form. -/
def IsSelfDual (C : Submodule 𝔽₂ V24) : Prop :=
  C = orth C

/--
Specification of the **extended binary Golay code**:
a binary (12,24)-code which is doubly even, self-dual, and has minimal weight 8.

This matches the book definition (binary (12,24)-Golay code). -/
structure IsExtendedBinaryGolayCode (C : Submodule 𝔽₂ V24) : Prop where
  finrank_eq : Module.finrank 𝔽₂ C = 12
  self_dual : IsSelfDual C
  doubly_even : IsDoublyEven C
  min_weight : MinWeightAtLeast C 8

/-- A bundled type of “some submodule together with a proof it is an extended binary Golay code”. -/
def ExtendedBinaryGolayCode : Type :=
  { C : Submodule 𝔽₂ V24 // IsExtendedBinaryGolayCode C }

end Predicates

section BasicConsequences

/-- If `C` is a Golay code, then it is even. -/
lemma golay_even {C : Submodule 𝔽₂ V24} (h : IsExtendedBinaryGolayCode C) : IsEven C :=
  doublyEven_implies_even h.doubly_even

/--
A tiny convenience: under `IsExtendedBinaryGolayCode`, nonzero codewords have weight ≥ 8. -/
lemma golay_weight_ge_eight {C : Submodule 𝔽₂ V24} (h : IsExtendedBinaryGolayCode C)
    {c : V24} (hc : c ∈ C) (hne : c ≠ 0) : 8 ≤ weight c :=
  h.min_weight c hc hne

end BasicConsequences




/-!
## Part A. Put your concrete generator matrix into Lean

We store the 12×24 binary matrix as a `List (List Nat)` and index into it.

Then convert entries `0/1` into `𝔽₂` by coercion `(n : 𝔽₂)`.
-/

section GeneratorMatrix

/-- Your 12×24 generator matrix data (as 0/1 naturals). -/
def GList : List (List Nat) :=
[
  [1,0,0,0,0,0,0,0,0,0,0,0,  1,0,0,1,1,1,1,1,0,0,0,1],
  [0,1,0,0,0,0,0,0,0,0,0,0,  0,1,0,0,1,1,1,1,1,0,1,0],
  [0,0,1,0,0,0,0,0,0,0,0,0,  0,0,1,0,0,1,1,1,1,1,0,1],
  [0,0,0,1,0,0,0,0,0,0,0,0,  1,0,0,1,0,0,1,1,1,1,1,0],
  [0,0,0,0,1,0,0,0,0,0,0,0,  1,1,0,0,1,0,0,1,1,1,0,1],
  [0,0,0,0,0,1,0,0,0,0,0,0,  1,1,1,0,0,1,0,0,1,1,1,0],
  [0,0,0,0,0,0,1,0,0,0,0,0,  1,1,1,1,0,0,1,0,0,1,0,1],
  [0,0,0,0,0,0,0,1,0,0,0,0,  1,1,1,1,1,0,0,1,0,0,1,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,  0,1,1,1,1,1,0,0,1,0,0,1],
  [0,0,0,0,0,0,0,0,0,1,0,0,  0,0,1,1,1,1,1,0,0,1,1,0],
  [0,0,0,0,0,0,0,0,0,0,1,0,  0,1,0,1,0,1,0,1,0,1,1,1],
  [0,0,0,0,0,0,0,0,0,0,0,1,  1,0,1,0,1,0,1,0,1,0,1,1]
]

/-- Sanity: GList has 12 rows. -/
lemma GList_length : GList.length = 12 := by decide

/-- All rows in `GList` have length 24. -/
lemma GList_all_rows_length :
    ∀ row ∈ GList, row.length = 24 := by
  decide

lemma GList_row_length (i : Fin 12) :
    (GList.get ⟨i.1, by simp [GList_length]⟩).length = 24 := by
  -- 取 row := GList.get ...
  have hmem :
      (GList.get ⟨i.1, by simp [GList_length]⟩) ∈ GList := by
    exact List.get_mem GList ⟨i.1, by simp [GList_length]⟩
  exact GList_all_rows_length _ hmem

/-- Access the (i,j)-entry of the raw Nat matrix (0/1). -/
def GEntryNat (i : Fin 12) (j : Fin 24) : Nat :=
  let row := GList.get ⟨i.1, by simp [GList_length]⟩
  have hlen : row.length = 24 := by
    simpa [row] using (GList_row_length i)
  row.get ⟨j.1, by simp [hlen]⟩


/-- The generator matrix over `𝔽₂`. -/
def G : Matrix (Fin 12) (Fin 24) 𝔽₂ :=
  fun i j => (GEntryNat i j : 𝔽₂)

end GeneratorMatrix

/-!
## Part B. Define the encoder `enc` and the code `C = range(enc)`
-/

section Encoder

/-- Linear encoder from 12-bit messages to 24-bit codewords via the generator matrix. -/
def enc : Msg →ₗ[𝔽₂] V24 :=
by
  classical
  refine
  { toFun := fun m => fun j => ∑ i : Fin 12, m i * G i j
    map_add' := ?_
    map_smul' := ?_ }
  · intro m₁ m₂
    funext j
    -- linearity in `m`
    simp [Finset.sum_add_distrib, add_mul]
  · intro a m
    funext j
    -- pull scalar out of sum
    simp [Finset.mul_sum, mul_left_comm, mul_comm]

/-- The code as the range of `enc`. -/
def C : Submodule 𝔽₂ V24 :=
  LinearMap.range enc

/-- Convenient membership characterization. -/
lemma mem_C_iff {c : V24} : c ∈ C ↔ ∃ m : Msg, enc m = c := Iff.rfl

end Encoder

/-!
## Part C. Four properties

**Lean-friendly plan**:

1) Prove `finrank C = 12` by proving `enc` is injective (or directly by computation).

2) Prove `self_dual` using
   - (a) self-orthogonality: `C ≤ orth C` (often from `G * Gᵀ = 0`)
   - (b) dimension count: `finrank C = 12` and `finrank (orth C) = 24 - finrank C`.

3) Prove `doubly_even` and `min_weight` by finite enumeration on `Msg` (4096 cases),
   using `native_decide` after you phrase the goal in a decidable way.
-/

section ProofSkeleton

/-!
### (1) finrank = 12
You have two viable routes:

- **Route A (algebraic):** show injective using the left `I₁₂` block.
- **Route B (computational):** show `ker enc = ⊥` by enumerating all `m : Msg`
  and checking `enc m = 0 → m = 0`.

Below is a stub for Route A (recommended long-term), but Route B is often faster to implement first.
-/

/-- Embed `Fin 12` into `Fin 24` (as the first 12 coordinates). -/
def j12 (k : Fin 12) : Fin 24 :=
  ⟨k.1, lt_trans k.2 (by decide : (12 : Nat) < 24)⟩

/--
Left 12×12 block of your concrete generator matrix is the identity:
`G i (j12 k) = if i = k then 1 else 0`.
-/
lemma G_leftBlock_is_id (i k : Fin 12) :
    G i (j12 k) = (if i = k then (1 : 𝔽₂) else 0) := by
  -- This is purely finite computation from the literal `GList` data.
  -- After `fin_cases`, there are no free variables, so `decide` can close it.
  fin_cases i <;> fin_cases k <;> decide

/-- On the first 12 coordinates, the encoder returns the message bits. -/
lemma enc_coord_left (m : Msg) (k : Fin 12) :
    (enc m) (j12 k) = m k := by
  classical
  -- unfold `enc` to its coordinate formula
  -- (enc m) j = ∑ i, m i * G i j
  have : (enc m) (j12 k) = ∑ i : Fin 12, m i * G i (j12 k) := by
    simp [enc]
  -- rewrite G using the identity-block lemma, then sum the ite
  calc
    (enc m) (j12 k)
        = ∑ i : Fin 12, m i * G i (j12 k) := this
    _   = ∑ i : Fin 12, (if i = k then m k else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          by_cases h : i = k
          · subst h
            simp [G_leftBlock_is_id]
          · simp [G_leftBlock_is_id, h]
    _   = m k := by simp

/-- The encoder is injective (because the left block is `I₁₂`). -/
lemma enc_injective : Function.Injective enc := by
  intro m₁ m₂ h
  funext k
  -- compare the k-th (embedded) coordinate of both codewords
  have hk : (enc m₁) (j12 k) = (enc m₂) (j12 k) :=
    congrArg (fun v => v (j12 k)) h
  -- replace those coordinates by `m₁ k` and `m₂ k`
  simpa [enc_coord_left] using hk



/-- finrank of the code is 12. -/
lemma finrank_C : Module.finrank 𝔽₂ C = 12 := by
  -- ker(enc)=⊥ from injectivity
  have hker : LinearMap.ker enc = ⊥ :=
    LinearMap.ker_eq_bot_of_injective enc_injective
  -- hence finrank(ker)=0
  have hker0 : Module.finrank 𝔽₂ (LinearMap.ker enc) = 0 := by simp [hker]
  -- finrank(Msg)=12
  have hmsg : Module.finrank 𝔽₂ Msg = 12 := by
    simp [Msg]
  -- rank-nullity
  have h :=
    LinearMap.finrank_range_add_finrank_ker enc
      -- h : finrank(range) + finrank(ker) = finrank(Msg)
  -- rewrite ker and Msg finranks into h, then cancel "+ 0"
  have : Module.finrank 𝔽₂ (LinearMap.range enc) + 0 = 12 := by
    simpa [hker0, hmsg] using h
  -- now simplify a+0=12 to a=12
  have hrange : Module.finrank 𝔽₂ (LinearMap.range enc) = 12 := by
    simpa [Nat.add_zero] using this
  -- C = range enc
  simpa [C] using hrange





/-!
### (2) self-dual

You can do:
- prove `C ≤ orth C` (self-orthogonal)
- prove both have finrank 12, thus equal.

Self-orthogonality can be proved either:
- algebraically from `G * Gᵀ = 0` over `𝔽₂`, or
- computationally: check `∀ m₁ m₂, stdBilin (enc m₁) (enc m₂) = 0` by finite enumeration.
-/

/-- Self-duality: C ≤ orth C. -/
lemma C_le_orth : C ≤ orth C := by
  classical
  -- Generator rows as vectors in `V24`.
  let row : Fin 12 → V24 := fun i => fun j => G i j
  -- Pairwise orthogonality of generator rows (finite computation on the literal matrix).
  have row_orth : ∀ i k : Fin 12, stdBilin (row i) (row k) = 0 := by
    intro i k
    fin_cases i <;> fin_cases k <;> decide
  -- Encoding is the (finite) linear combination of the generator rows.
  have enc_eq_sum_rows : ∀ m : Msg, enc m = ∑ i : Fin 12, m i • row i := by
    intro m
    ext j
    simp [enc, row, Pi.smul_apply, smul_eq_mul]
  -- `stdBilin` distributes over finset sums in the left argument.
  have bilin_sum_left :
      ∀ (s : Finset (Fin 12)) (f : Fin 12 → V24) (y : V24),
        stdBilin (Finset.sum s f) y = Finset.sum s (fun i => stdBilin (f i) y) := by
    intro s f y
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha hs
      simp [Finset.sum_insert, ha]
  -- `stdBilin` distributes over finset sums in the right argument.
  have bilin_sum_right :
      ∀ (s : Finset (Fin 12)) (f : Fin 12 → V24) (x : V24),
        stdBilin x (Finset.sum s f) = Finset.sum s (fun i => stdBilin x (f i)) := by
    intro s f x
    classical
    refine Finset.induction_on s ?_ ?_
    · simp [LinearMap.BilinForm.zero_right]
    · intro a s ha hs
      simp [Finset.sum_insert, ha, hs, LinearMap.BilinForm.add_right]
  -- Any two encoded words are orthogonal w.r.t. `stdBilin`.
  have enc_orth : ∀ m₁ m₂ : Msg, stdBilin (enc m₁) (enc m₂) = 0 := by
    intro m₁ m₂
    -- Expand both `enc`s into sums of rows, then use bilinearity + `row_orth`.
    simp [enc_eq_sum_rows, row_orth]
  -- Now show `C ≤ orth C`.
  intro c hc
  rcases (mem_C_iff.mp hc) with ⟨m, rfl⟩
  -- Expand membership in the orthogonal complement.
  simp only [LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  rcases (mem_C_iff.mp hy) with ⟨m', rfl⟩
  exact enc_orth m' m





/-- Self-duality: C = orth C. -/
lemma self_dual_C : IsSelfDual C := by
  classical
  sorry

/-!
### (3) doubly even and (4) min weight ≥ 8, via finite enumeration

Key trick: reduce the quantification over `c ∈ C` to quantification over `m : Msg`,
since every codeword is `enc m`.

Then use `native_decide` on a decidable statement over a finite type.
-/

/-- Doubly-even on the range: check all `m` have `weight (enc m) % 4 = 0`. -/
lemma doubly_even_C : IsDoublyEven C := by
  classical
  intro c hc
  rcases (mem_C_iff.mp hc) with ⟨m, rfl⟩
  -- Now goal is `weight (enc m) % 4 = 0`.
  --
  -- TODO: this is a perfect place for a `native_decide` proof *once* you set it up as
  -- a decidable lemma about all `m : Msg`.
  --
  -- One common pattern:
  --   have hall : ∀ m : Msg, weight (enc m) % 4 = 0 := by
  --     native_decide
  --   exact hall m
  --
  sorry

/-- Minimal weight ≥ 8: check all nonzero `enc m` have weight ≥ 8. -/
lemma min_weight_C : MinWeightAtLeast C 8 := by
  classical
  intro c hc hne
  rcases (mem_C_iff.mp hc) with ⟨m, rfl⟩
  -- Now goal: `8 ≤ weight (enc m)` given `enc m ≠ 0`.
  --
  -- TODO: again, set up a global `hall : ∀ m, enc m ≠ 0 → 8 ≤ weight (enc m)` by native_decide.
  --
  sorry

/-- Bundle everything: your concrete code `C` is an extended binary Golay code. -/
theorem C_is_extended_binary_golay : IsExtendedBinaryGolayCode C :=
by
  refine
  { finrank_eq := finrank_C
    self_dual := self_dual_C
    doubly_even := doubly_even_C
    min_weight := min_weight_C }

end ProofSkeleton



end Golay
