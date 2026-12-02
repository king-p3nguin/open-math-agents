import OMAStatements.S_oeis_a179772

-- Problem: A179772: Position of ones in A179771.
-- Upstream: statements/oeis-a179772.lean (declaration OMA.S_oeis_a179772.main)
-- Credit: @king-p3nguin

namespace OMAProofA179772

open OMA.S_oeis_a179772

/-- Full binary trees modelling the Dyck-word encodings of A014486. -/
inductive BinTree where
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree
  deriving DecidableEq

def BinTree.size : BinTree → ℕ
  | .leaf => 0
  | .node l r => 1 + l.size + r.size

def BinTree.encode : BinTree → ℕ
  | .leaf => 0
  | .node l r =>
      2 ^ (2 * l.size + 1 + 2 * r.size) + l.encode * 2 ^ (1 + 2 * r.size) + r.encode

def BinTree.mirror : BinTree → BinTree
  | .leaf => .leaf
  | .node l r => .node r.mirror l.mirror

mutual
def a082356 : BinTree → BinTree
  | .leaf => .leaf
  | .node l r => a082356Go l (a082356 r)

def a082356Go : BinTree → BinTree → BinTree
  | .leaf, ar => .node .leaf ar
  | .node .leaf lr, ar => .node (a082356Go lr ar) .leaf
  | .node (.node a b) lr, ar => .node (a082356Go a (a082356 b)) (a082356Go lr ar)
end

mutual
def psi : BinTree → BinTree
  | .leaf => .leaf
  | .node l r => psiGo l (psi r)

def psiGo : BinTree → BinTree → BinTree
  | .leaf, pr => .node pr .leaf
  | .node .leaf lr, pr => .node .leaf (psiGo lr pr)
  | .node (.node a b) lr, pr => .node (psiGo lr pr) (psiGo a (psi b))
end

def invGma : BinTree → BinTree → BinTree
  | .leaf, r => .node .leaf r
  | .node a b, .leaf => .node (.node .leaf a) b
  | .node a b, .node c d => .node (.node (.node a b) c) d

def a082355 : BinTree → BinTree
  | .leaf => .leaf
  | .node l r => invGma (a082355 l) (a082355 r)

def F (t : BinTree) : BinTree := .node (psi t) .leaf

def iterF : ℕ → BinTree → BinTree
  | 0, t => t
  | n + 1, t => iterF n (F t)

def T1 : BinTree := .node .leaf (.node .leaf (.node .leaf .leaf))
def L1 : BinTree := .node .leaf .leaf
def X4 : BinTree := .node L1 (.node L1 .leaf)

def template (w v : BinTree) : BinTree :=
  .node (.node (.node .leaf (.node L1 (.node (.node w L1) L1)))
               (.node .leaf (.node (.node X4 v) .leaf))) .leaf

def wNext (w : BinTree) : BinTree :=
  .node (psi (psi (psi (.node (psi w) .leaf)))) .leaf

def vNext (v : BinTree) : BinTree :=
  psi (psi (.node (psi (.node (psi v) .leaf)) .leaf))

-- Section 1: Basic tree identities

lemma size_mirror (t : BinTree) : t.mirror.size = t.size := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      simp only [BinTree.mirror, BinTree.size, ihl, ihr]
      omega

lemma invGma_size (l r : BinTree) : (invGma l r).size = 1 + l.size + r.size := by
  cases l with
  | leaf => simp [invGma, BinTree.size]
  | node a b =>
      cases r with
      | leaf => simp [invGma, BinTree.size]; omega
      | node c d => simp [invGma, BinTree.size]; omega

lemma size_a082355 (t : BinTree) : (a082355 t).size = t.size := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      simp only [a082355, invGma_size, BinTree.size, ihl, ihr]

lemma a082355_isNode (l r : BinTree) : ∃ a b, a082355 (.node l r) = .node a b := by
  simp only [a082355]
  cases a082355 l with
  | leaf => exact ⟨.leaf, a082355 r, rfl⟩
  | node x y =>
      cases a082355 r with
      | leaf => exact ⟨.node .leaf x, y, rfl⟩
      | node z w => exact ⟨.node (.node x y) z, w, rfl⟩

lemma a082356Go_isNode (l ar : BinTree) : ∃ a b, a082356Go l ar = .node a b := by
  cases l with
  | leaf => exact ⟨.leaf, ar, rfl⟩
  | node ll lr =>
      cases ll with
      | leaf => exact ⟨a082356Go lr ar, .leaf, rfl⟩
      | node x y => exact ⟨a082356Go x (a082356 y), a082356Go lr ar, rfl⟩

lemma a082356_isNode (l r : BinTree) : ∃ a b, a082356 (.node l r) = .node a b :=
  a082356Go_isNode l (a082356 r)

lemma psiGo_isNode (l pr : BinTree) : ∃ a b, psiGo l pr = .node a b := by
  cases l with
  | leaf => exact ⟨pr, .leaf, rfl⟩
  | node ll lr =>
      cases ll with
      | leaf => exact ⟨.leaf, psiGo lr pr, rfl⟩
      | node x y => exact ⟨psiGo lr pr, psiGo x (psi y), rfl⟩

lemma psi_isNode (l r : BinTree) : ∃ a b, psi (.node l r) = .node a b :=
  psiGo_isNode l (psi r)

lemma mirror_a082356_strong : ∀ n : ℕ, ∀ t : BinTree, t.size ≤ n →
    (a082356 t).mirror = psi t ∧
    ∀ ar : BinTree, (a082356Go t ar).mirror = psiGo t ar.mirror := by
  intro n
  induction n with
  | zero =>
      intro t ht
      cases t with
      | leaf => exact ⟨rfl, fun ar => rfl⟩
      | node l r => simp [BinTree.size] at ht
  | succ n ih =>
      intro t ht
      cases t with
      | leaf => exact ⟨rfl, fun ar => rfl⟩
      | node l r =>
          have h1 : ∀ ar, (a082356Go (.node l r) ar).mirror = psiGo (.node l r) ar.mirror := by
            intro ar
            cases l with
            | leaf =>
                have hr := (ih r (by simp [BinTree.size] at ht; omega)).2 ar
                simp only [a082356Go, psiGo, BinTree.mirror, hr]
            | node a b =>
                have hr := (ih r (by simp [BinTree.size] at ht; omega)).2 ar
                have hb := (ih b (by simp [BinTree.size] at ht; omega)).1
                have ha := (ih a (by simp [BinTree.size] at ht; omega)).2 (a082356 b)
                simp only [a082356Go, psiGo, BinTree.mirror, hr, ha, hb]
          have h2 : (a082356 (.node l r)).mirror = psi (.node l r) := by
            have hr := (ih r (by simp [BinTree.size] at ht; omega)).1
            have hl := (ih l (by simp [BinTree.size] at ht; omega)).2 (a082356 r)
            simp only [a082356, psi, hl, hr]
          exact ⟨h2, h1⟩

lemma mirror_a082356 (t : BinTree) : (a082356 t).mirror = psi t :=
  (mirror_a082356_strong t.size t le_rfl).1

lemma size_psi_strong : ∀ n : ℕ, ∀ t : BinTree, t.size ≤ n →
    (psi t).size = t.size ∧
    ∀ pr : BinTree, (psiGo t pr).size = 1 + t.size + pr.size := by
  intro n
  induction n with
  | zero =>
      intro t ht
      cases t with
      | leaf => exact ⟨rfl, fun pr => by simp [psiGo, BinTree.size]⟩
      | node l r => simp [BinTree.size] at ht
  | succ n ih =>
      intro t ht
      cases t with
      | leaf => exact ⟨rfl, fun pr => by simp [psiGo, BinTree.size]⟩
      | node l r =>
          have h1 : ∀ pr, (psiGo (.node l r) pr).size = 1 + (BinTree.node l r).size + pr.size := by
            intro pr
            cases l with
            | leaf =>
                have hr := (ih r (by simp [BinTree.size] at ht; omega)).2 pr
                simp only [psiGo, BinTree.size, hr]
                omega
            | node a b =>
                have hr := (ih r (by simp [BinTree.size] at ht; omega)).2 pr
                have hb := (ih b (by simp [BinTree.size] at ht; omega)).1
                have ha := (ih a (by simp [BinTree.size] at ht; omega)).2 (psi b)
                simp only [psiGo, BinTree.size, hr, ha, hb]
                omega
          have h2 : (psi (.node l r)).size = (BinTree.node l r).size := by
            have hr := (ih r (by simp [BinTree.size] at ht; omega)).1
            have hl := (ih l (by simp [BinTree.size] at ht; omega)).2 (psi r)
            simp only [psi, BinTree.size, hl, hr]
          exact ⟨h2, h1⟩

lemma size_psi (t : BinTree) : (psi t).size = t.size :=
  (size_psi_strong t.size t le_rfl).1

lemma a082355_a082356_strong : ∀ n : ℕ, ∀ t : BinTree, t.size ≤ n →
    a082355 (a082356 t) = t ∧
    ∀ ar : BinTree, a082355 (a082356Go t ar) = .node t (a082355 ar) := by
  intro n
  induction n with
  | zero =>
      intro t ht
      cases t with
      | leaf =>
          exact ⟨rfl, fun ar => by simp [a082356Go, a082355, invGma]⟩
      | node l r => simp [BinTree.size] at ht
  | succ n ih =>
      intro t ht
      cases t with
      | leaf =>
          exact ⟨rfl, fun ar => by simp [a082356Go, a082355, invGma]⟩
      | node l r =>
          have h1 : ∀ ar, a082355 (a082356Go (.node l r) ar) = .node (.node l r) (a082355 ar) := by
            intro ar
            cases l with
            | leaf =>
                have hr := (ih r (by simp [BinTree.size] at ht; omega)).2 ar
                simp only [a082356Go, a082355, hr, invGma]
            | node a b =>
                have hr := (ih r (by simp [BinTree.size] at ht; omega)).2 ar
                have hb := (ih b (by simp [BinTree.size] at ht; omega)).1
                have ha := (ih a (by simp [BinTree.size] at ht; omega)).2 (a082356 b)
                simp only [a082356Go, a082355, hr, ha, hb, invGma]
          have h2 : a082355 (a082356 (.node l r)) = .node l r := by
            have hr := (ih r (by simp [BinTree.size] at ht; omega)).1
            have hl := (ih l (by simp [BinTree.size] at ht; omega)).2 (a082356 r)
            simp only [a082356, hl, hr]
          exact ⟨h2, h1⟩

lemma a082355_a082356 (t : BinTree) : a082355 (a082356 t) = t :=
  (a082355_a082356_strong t.size t le_rfl).1

-- Section 2: Binary encoding and A079946

lemma encode_lt (t : BinTree) : t.encode < 2 ^ (2 * t.size) := by
  induction t with
  | leaf => simp [BinTree.encode, BinTree.size]
  | node l r ihl ihr =>
      simp only [BinTree.encode, BinTree.size]
      have h1 : r.encode < 2 ^ (1 + 2 * r.size) := by
        have hpow : 2 ^ (2 * r.size) ≤ 2 ^ (1 + 2 * r.size) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2 : (l.encode + 1) * 2 ^ (1 + 2 * r.size) ≤ 2 ^ (2 * l.size) * 2 ^ (1 + 2 * r.size) :=
        Nat.mul_le_mul_right _ ihl
      have h3 : 2 ^ (2 * l.size) * 2 ^ (1 + 2 * r.size) = 2 ^ (2 * l.size + 1 + 2 * r.size) := by
        rw [← pow_add]
        congr 1
        omega
      have h4 : 2 ^ (2 * (1 + l.size + r.size)) =
          2 ^ (2 * l.size + 1 + 2 * r.size) + 2 ^ (2 * l.size + 1 + 2 * r.size) := by
        rw [show 2 * (1 + l.size + r.size) = (2 * l.size + 1 + 2 * r.size) + 1 by omega, pow_succ]
        omega
      nlinarith

lemma encode_ge (l r : BinTree) :
    2 ^ (2 * (BinTree.node l r).size - 1) ≤ (BinTree.node l r).encode := by
  simp only [BinTree.encode, BinTree.size]
  have heq : 2 * (1 + l.size + r.size) - 1 = 2 * l.size + 1 + 2 * r.size := by omega
  rw [heq]
  omega

lemma encode_pos (l r : BinTree) : 0 < (BinTree.node l r).encode := by
  have h := encode_ge l r
  have hp : 0 < 2 ^ (2 * (BinTree.node l r).size - 1) := by positivity
  omega

lemma log_encode (l r : BinTree) :
    Nat.log 2 (BinTree.node l r).encode = 2 * (BinTree.node l r).size - 1 := by
  rw [Nat.log_eq_iff (Or.inr ⟨by omega, Nat.ne_of_gt (encode_pos l r)⟩)]
  refine ⟨encode_ge l r, ?_⟩
  have hlt := encode_lt (.node l r)
  have heq : 2 * (BinTree.node l r).size - 1 + 1 = 2 * (BinTree.node l r).size := by
    simp [BinTree.size]; omega
  rw [heq]
  exact hlt

lemma A079946_encode (l r : BinTree) :
    A079946 (BinTree.node l r).encode = (BinTree.node (.node l r) .leaf).encode := by
  have hne : (BinTree.node l r).encode ≠ 0 := Nat.ne_of_gt (encode_pos l r)
  simp only [A079946, hne, ↓reduceIte, log_encode]
  have heq : 2 * (BinTree.node l r).size - 1 + 1 = 2 * (BinTree.node l r).size := by
    simp [BinTree.size]; omega
  rw [heq]
  simp only [BinTree.encode, BinTree.size]
  have heq2 : 2 * (1 + l.size + r.size) + 1 + 2 * 0 = 2 * (1 + l.size + r.size) + 1 := by omega
  rw [heq2, pow_succ]
  ring

-- Section 3: tbA057163 corresponds to BinTree.mirror

def bits : BinTree → List ℕ
  | .leaf => []
  | .node l r => bits r ++ [0] ++ bits l ++ [1]

lemma bits_length (t : BinTree) : (bits t).length = 2 * t.size := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      simp only [bits, List.length_append, List.length_singleton, BinTree.size, ihl, ihr]
      omega

lemma bits_lt_two (t : BinTree) : ∀ d ∈ bits t, d < 2 := by
  induction t with
  | leaf => simp [bits]
  | node l r ihl ihr =>
      intro d hd
      simp only [bits, List.mem_append, List.mem_singleton] at hd
      rcases hd with ((hr | rfl) | hl) | rfl
      · exact ihr d hr
      · omega
      · exact ihl d hl
      · omega

lemma ofDigits_two_append (l1 l2 : List ℕ) :
    Nat.ofDigits 2 (l1 ++ l2) = Nat.ofDigits 2 l1 + 2 ^ l1.length * Nat.ofDigits 2 l2 := by
  induction l1 with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
      simp only [List.cons_append, Nat.ofDigits, List.length_cons, ih, pow_succ]
      ring

lemma ofDigits_bits (t : BinTree) : Nat.ofDigits 2 (bits t) = t.encode := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      simp only [bits, ofDigits_two_append, List.length_append, List.length_singleton,
        bits_length, ihl, ihr, Nat.ofDigits, BinTree.encode]
      have h1 : 2 ^ (2 * r.size + 1 + 2 * l.size) = 2 ^ (2 * l.size + 1 + 2 * r.size) := by
        congr 1; omega
      have h2 : 2 ^ (2 * r.size + 1) = 2 ^ (1 + 2 * r.size) := by
        congr 1; omega
      rw [h1, h2]
      ring

lemma digits_encode (l r : BinTree) :
    Nat.digits 2 (BinTree.node l r).encode = bits (.node l r) := by
  rw [← ofDigits_bits (.node l r)]
  apply Nat.digits_ofDigits 2 (by omega) (bits (.node l r)) (bits_lt_two (.node l r))
  intro hne
  simp [bits]

lemma foldl_tbA057163Step (t : BinTree) (st : List (ℕ × ℕ)) :
    (bits t).foldl tbA057163Step ((0, 1) :: st) =
      (2 * t.mirror.encode, 2 * t.size + 1) :: st := by
  induction t generalizing st with
  | leaf =>
      simp [bits, BinTree.mirror, BinTree.encode, BinTree.size]
  | node l r ihl ihr =>
      simp only [bits, List.foldl_append, ihr, List.foldl_cons, List.foldl_nil]
      change tbA057163Step
        ((bits l).foldl tbA057163Step ((0, 1) :: (2 * r.mirror.encode, 2 * r.size + 1) :: st)) 1 = _
      rw [ihl]
      simp only [tbA057163Step, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        BinTree.mirror, BinTree.encode, BinTree.size, size_mirror]
      congr 1
      ext
      · have e1 : (2 * l.size + 1) + (2 * r.size + 1) = (2 * r.size + 1 + 2 * l.size) + 1 := by omega
        have e2 : 2 * l.size + 1 = (1 + 2 * l.size) := by omega
        rw [e1, e2, pow_succ]
        ring
      · omega

lemma tbA057163_encode (l r : BinTree) :
    tbA057163 (BinTree.node l r).encode = (BinTree.node l r).mirror.encode := by
  simp only [tbA057163, digits_encode, foldl_tbA057163Step]
  omega

-- Section 4: tbA082356 corresponds to a082356 via quaternary encoding and a082355

def qbits : BinTree → List ℕ
  | .leaf => []
  | .node .leaf .leaf => []
  | .node .leaf (.node c d) => qbits (.node c d) ++ [1]
  | .node (.node a b) .leaf => qbits (.node a b) ++ [2]
  | .node (.node a b) (.node c d) => qbits (.node c d) ++ [0] ++ qbits (.node a b) ++ [3]

def qval0 : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 4 * qval0 ds

def qval (qs : List ℕ) : ℕ := 4 ^ qs.length + qval0 qs

def step4 (st : List (ℕ × ℕ)) (d : ℕ) : List (ℕ × ℕ) :=
  match d, st with
  | 0, s => (4, 3) :: s
  | 1, (rt, rs) :: s => (2 ^ (1 + rs) + rt, rs + 2) :: s
  | 2, (lt, ls) :: s => (2 ^ (ls + 1) + lt * 2, ls + 2) :: s
  | _, (lt, ls) :: (rt, rs) :: s => (2 ^ (ls + rs) + lt * 2 ^ rs + rt, 1 + ls + rs) :: s
  | _, s => s

lemma qval0_append (l1 l2 : List ℕ) :
    qval0 (l1 ++ l2) = qval0 l1 + 4 ^ l1.length * qval0 l2 := by
  induction l1 with
  | nil => simp [qval0]
  | cons d ds ih =>
      simp only [List.cons_append, qval0, List.length_cons, ih, pow_succ]
      ring

lemma qval_cons (d : ℕ) (ds : List ℕ) : qval (d :: ds) = d + 4 * qval ds := by
  simp only [qval, qval0, List.length_cons, pow_succ]
  ring

lemma qval_pos (qs : List ℕ) : 1 ≤ qval qs := by
  simp only [qval]
  have : 1 ≤ 4 ^ qs.length := Nat.one_le_pow _ _ (by omega)
  omega

lemma qbits_length (t : BinTree) : ∀ l r, t = .node l r → (qbits t).length + 1 = t.size := by
  induction t with
  | leaf => intro l r h; cases h
  | node l r ihl ihr =>
      intro l' r' h
      cases h
      cases l with
      | leaf =>
          cases r with
          | leaf => simp [qbits, BinTree.size]
          | node c d =>
              have hr := ihr c d rfl
              simp only [qbits, List.length_append, List.length_singleton, BinTree.size] at hr ⊢
              omega
      | node a b =>
          cases r with
          | leaf =>
              have hl := ihl a b rfl
              simp only [qbits, List.length_append, List.length_singleton, BinTree.size] at hl ⊢
              omega
          | node c d =>
              have hl := ihl a b rfl
              have hr := ihr c d rfl
              simp only [qbits, List.length_append, List.length_singleton, BinTree.size] at hl hr ⊢
              omega

lemma qbits_lt_four (t : BinTree) : ∀ d ∈ qbits t, d < 4 := by
  induction t with
  | leaf => simp [qbits]
  | node l r ihl ihr =>
      cases l with
      | leaf =>
          cases r with
          | leaf => simp [qbits]
          | node c d =>
              intro x hx
              simp only [qbits, List.mem_append, List.mem_singleton] at hx
              rcases hx with hr | rfl
              · exact ihr x hr
              · omega
      | node a b =>
          cases r with
          | leaf =>
              intro x hx
              simp only [qbits, List.mem_append, List.mem_singleton] at hx
              rcases hx with hl | rfl
              · exact ihl x hl
              · omega
          | node c d =>
              intro x hx
              simp only [qbits, List.mem_append, List.mem_singleton] at hx
              rcases hx with ((hr | rfl) | hl) | rfl
              · exact ihr x hr
              · omega
              · exact ihl x hl
              · omega

lemma tbA082356Aux_qval (qs : List ℕ) (hqs : ∀ d ∈ qs, d < 4) (st : List (ℕ × ℕ)) :
    tbA082356Aux (qval qs) st =
      match qs.foldl step4 st with
      | (t, _) :: _ => t / 2
      | [] => 0 := by
  induction qs generalizing st with
  | nil =>
      rw [tbA082356Aux.eq_def]
      simp only [qval, qval0, List.length_nil, pow_zero, add_zero, show (1 : ℕ) ≤ 2 by omega,
        ↓reduceIte, List.foldl_nil]
      cases st <;> rfl
  | cons d ds ih =>
      have hd : d < 4 := hqs d (List.mem_cons_self)
      have hds : ∀ x ∈ ds, x < 4 := fun x hx => hqs x (List.mem_cons_of_mem d hx)
      have hpos : 1 ≤ qval ds := qval_pos ds
      have hgt : ¬ (qval (d :: ds) ≤ 2) := by
        rw [qval_cons]; omega
      have hmod : qval (d :: ds) % 4 = d := by
        rw [qval_cons]; omega
      have hdiv : qval (d :: ds) / 4 = qval ds := by
        rw [qval_cons]; omega
      rw [tbA082356Aux.eq_def]
      simp only [hgt, ↓reduceIte, hmod, hdiv, List.foldl_cons]
      exact ih hds (step4 st d)

lemma foldl_step4_qbits (t : BinTree) : ∀ l r, t = .node l r → ∀ st : List (ℕ × ℕ),
    (qbits t).foldl step4 ((4, 3) :: st) = (2 * t.encode, 2 * t.size + 1) :: st := by
  induction t with
  | leaf => intro l r h; cases h
  | node l r ihl ihr =>
      intro l' r' h st
      cases h
      cases l with
      | leaf =>
          cases r with
          | leaf =>
              simp [qbits, BinTree.encode, BinTree.size]
          | node c d =>
              simp only [qbits, List.foldl_append, ihr c d rfl st, List.foldl_cons, List.foldl_nil,
                step4, BinTree.encode, BinTree.size]
              congr 1
              ext
              · have e1 : 1 + (2 * (1 + c.size + d.size) + 1) =
                    (2 * 0 + 1 + 2 * (1 + c.size + d.size)) + 1 := by omega
                rw [e1, pow_succ]
                ring
              · omega
      | node a b =>
          cases r with
          | leaf =>
              simp only [qbits, List.foldl_append, ihl a b rfl st, List.foldl_cons, List.foldl_nil,
                step4, BinTree.encode, BinTree.size]
              congr 1
              ext
              · have e1 : (2 * (1 + a.size + b.size) + 1) + 1 =
                    (2 * (1 + a.size + b.size) + 1 + 2 * 0) + 1 := by omega
                rw [e1, pow_succ]
                ring
              · omega
          | node c d =>
              simp only [qbits, List.foldl_append, ihr c d rfl st, List.foldl_cons, List.foldl_nil]
              change step4 ((qbits (.node a b)).foldl step4
                  ((4, 3) :: (2 * (BinTree.node c d).encode, 2 * (BinTree.node c d).size + 1) :: st)) 3 = _
              rw [ihl a b rfl]
              simp only [step4, BinTree.encode, BinTree.size]
              congr 1
              ext
              · have e1 : (2 * (1 + a.size + b.size) + 1) + (2 * (1 + c.size + d.size) + 1) =
                    (2 * (1 + a.size + b.size) + 1 + 2 * (1 + c.size + d.size)) + 1 := by omega
                have e2 : 2 * (1 + c.size + d.size) + 1 = 1 + 2 * (1 + c.size + d.size) := by omega
                rw [e1, e2, pow_succ]
                ring
              · omega

lemma four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ (2 * k) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

lemma two_mul_qval_qbits (t : BinTree) : ∀ l r, t = .node l r →
    2 * qval (qbits t) = (a082355 t).encode := by
  induction t with
  | leaf => intro l r h; cases h
  | node l r ihl ihr =>
      intro l' r' h
      cases h
      cases l with
      | leaf =>
          cases r with
          | leaf =>
              simp [qbits, qval, qval0, a082355, invGma, BinTree.encode, BinTree.size]
          | node c d =>
              have hr := ihr c d rfl
              have hlen : (qbits (.node c d)).length + 1 = (BinTree.node c d).size :=
                qbits_length (.node c d) c d rfl
              set k := (qbits (.node c d)).length
              have hsz : (a082355 (.node c d)).size = k + 1 := by
                rw [size_a082355]; omega
              change 2 * qval (qbits (.node c d) ++ [1]) =
                (invGma .leaf (a082355 (.node c d))).encode
              simp only [qval, List.length_append, List.length_singleton,
                qval0_append, qval0, invGma, BinTree.encode, BinTree.size, hsz]
              have hr' : 2 * (4 ^ k + qval0 (qbits (.node c d))) = (a082355 (.node c d)).encode := by
                simpa [qval, k] using hr
              have hpow : 2 ^ (2 * 0 + 1 + 2 * (k + 1)) = 8 * 4 ^ k := by
                rw [four_pow_eq]
                have : 2 * 0 + 1 + 2 * (k + 1) = 2 * k + 3 := by omega
                rw [this, pow_add]
                ring
              rw [hpow, pow_succ]
              linarith
      | node a b =>
          cases r with
          | leaf =>
              have hl := ihl a b rfl
              have hlen : (qbits (.node a b)).length + 1 = (BinTree.node a b).size :=
                qbits_length (.node a b) a b rfl
              set k := (qbits (.node a b)).length
              obtain ⟨x, y, hxy⟩ := a082355_isNode a b
              have hsz : x.size + y.size = k := by
                have := size_a082355 (.node a b)
                rw [hxy, BinTree.size] at this
                omega
              have hl' : 2 * (4 ^ k + qval0 (qbits (.node a b))) = (BinTree.node x y).encode := by
                rw [← hxy]; simpa [qval, k] using hl
              change 2 * qval (qbits (.node a b) ++ [2]) =
                (invGma (a082355 (.node a b)) .leaf).encode
              rw [hxy]
              simp only [qval, List.length_append, List.length_singleton,
                qval0_append, qval0, invGma, BinTree.encode, BinTree.size] at hl' ⊢
              have p1 : 2 ^ (2 * (1 + 0 + x.size) + 1 + 2 * y.size) = 8 * 4 ^ k := by
                rw [four_pow_eq]
                have : 2 * (1 + 0 + x.size) + 1 + 2 * y.size = 2 * k + 3 := by omega
                rw [this, pow_add]; ring
              have p2 : 2 ^ (2 * 0 + 1 + 2 * x.size) * 2 ^ (1 + 2 * y.size) = 4 * 4 ^ k := by
                rw [← pow_add, four_pow_eq]
                have : (2 * 0 + 1 + 2 * x.size) + (1 + 2 * y.size) = 2 * k + 2 := by omega
                rw [this, pow_add]; ring
              have p3 : 2 ^ (2 * x.size + 1 + 2 * y.size) = 2 * 4 ^ k := by
                rw [four_pow_eq]
                have : 2 * x.size + 1 + 2 * y.size = 2 * k + 1 := by omega
                rw [this, pow_add]; ring
              rw [p3] at hl'
              rw [p1, add_mul]
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [p2, pow_succ]
              linarith
          | node c d =>
              have hl := ihl a b rfl
              have hr := ihr c d rfl
              have hlenL : (qbits (.node a b)).length + 1 = (BinTree.node a b).size :=
                qbits_length (.node a b) a b rfl
              have hlenR : (qbits (.node c d)).length + 1 = (BinTree.node c d).size :=
                qbits_length (.node c d) c d rfl
              set kl := (qbits (.node a b)).length
              set kr := (qbits (.node c d)).length
              obtain ⟨x, y, hxy⟩ := a082355_isNode a b
              obtain ⟨z, w, hzw⟩ := a082355_isNode c d
              have hszL : (BinTree.node x y).size = kl + 1 := by
                rw [← hxy, size_a082355]; omega
              have hszR : z.size + w.size = kr := by
                have := size_a082355 (.node c d)
                rw [hzw, BinTree.size] at this
                omega
              have hl' : 2 * (4 ^ kl + qval0 (qbits (.node a b))) = (BinTree.node x y).encode := by
                rw [← hxy]; simpa [qval, kl] using hl
              have hr' : 2 * (4 ^ kr + qval0 (qbits (.node c d))) = (BinTree.node z w).encode := by
                rw [← hzw]; simpa [qval, kr] using hr
              change 2 * qval (qbits (.node c d) ++ [0] ++ qbits (.node a b) ++ [3]) =
                (invGma (a082355 (.node a b)) (a082355 (.node c d))).encode
              rw [hxy, hzw]
              simp only [qval, List.length_append, List.length_singleton,
                qval0_append, qval0, invGma]
              generalize BinTree.node x y = L' at hszL hl' ⊢
              simp only [BinTree.encode, BinTree.size] at hr' ⊢
              have pR : 2 ^ (2 * z.size + 1 + 2 * w.size) = 2 * 4 ^ kr := by
                rw [four_pow_eq]
                have : 2 * z.size + 1 + 2 * w.size = 2 * kr + 1 := by omega
                rw [this, pow_add]; ring
              rw [pR] at hr'
              have p1 : 2 ^ (2 * (1 + L'.size + z.size) + 1 + 2 * w.size) =
                  8 * 4 ^ (kr + 1 + kl) := by
                rw [four_pow_eq]
                have : 2 * (1 + L'.size + z.size) + 1 + 2 * w.size = 2 * (kr + 1 + kl) + 3 := by
                  omega
                rw [this, pow_add]; ring
              have p2 : 2 ^ (2 * L'.size + 1 + 2 * z.size) * 2 ^ (1 + 2 * w.size) =
                  4 * 4 ^ (kr + 1 + kl) := by
                rw [← pow_add, four_pow_eq]
                have : (2 * L'.size + 1 + 2 * z.size) + (1 + 2 * w.size) =
                    2 * (kr + 1 + kl) + 2 := by omega
                rw [this, pow_add]; ring
              have p3 : 2 ^ (1 + 2 * z.size) * 2 ^ (1 + 2 * w.size) = 4 ^ (kr + 1) := by
                rw [← pow_add, four_pow_eq]
                congr 1; omega
              have p4 : 4 ^ (kr + 1 + kl + 1) = 4 * 4 ^ (kr + 1 + kl) := by
                rw [pow_succ]; ring
              have p5 : 4 ^ (kr + 1) * 4 ^ kl = 4 ^ (kr + 1 + kl) := by
                rw [← pow_add]
              rw [p1, p4]
              have hmul : (2 ^ (2 * L'.size + 1 + 2 * z.size) +
                  L'.encode * 2 ^ (1 + 2 * z.size) + z.encode) * 2 ^ (1 + 2 * w.size) =
                  4 * 4 ^ (kr + 1 + kl) + L'.encode * 4 ^ (kr + 1) +
                  z.encode * 2 ^ (1 + 2 * w.size) := by
                rw [add_mul, add_mul, p2, mul_assoc, p3]
              rw [hmul]
              have hLmul : L'.encode * 4 ^ (kr + 1) =
                  2 * 4 ^ (kr + 1 + kl) + 2 * (4 ^ (kr + 1) * qval0 (qbits (.node a b))) := by
                rw [← hl']
                calc
                  2 * (4 ^ kl + qval0 (qbits (.node a b))) * 4 ^ (kr + 1)
                      = 2 * (4 ^ (kr + 1) * 4 ^ kl) + 2 * (4 ^ (kr + 1) * qval0 (qbits (.node a b))) := by ring
                  _ = 2 * 4 ^ (kr + 1 + kl) + 2 * (4 ^ (kr + 1) * qval0 (qbits (.node a b))) := by rw [p5]
              rw [hLmul]
              linarith

lemma tbA082356_encode (l r : BinTree) :
    tbA082356 (BinTree.node l r).encode = (a082356 (.node l r)).encode := by
  obtain ⟨a, b, hab⟩ := a082356_isNode l r
  have hinv : a082355 (.node a b) = .node l r := by
    rw [← hab, a082355_a082356]
  have hq : 2 * qval (qbits (.node a b)) = (BinTree.node l r).encode := by
    rw [two_mul_qval_qbits (.node a b) a b rfl, hinv]
  have hne : (BinTree.node l r).encode ≠ 0 := Nat.ne_of_gt (encode_pos l r)
  have hdiv : (BinTree.node l r).encode / 2 = qval (qbits (.node a b)) := by
    omega
  rw [tbA082356, if_neg hne, hdiv,
    tbA082356Aux_qval (qbits (.node a b)) (qbits_lt_four (.node a b)) [(4, 3)],
    foldl_step4_qbits (.node a b) a b rfl [], hab]
  simp only []
  omega

-- Section 5: Exact bridge between A122242 and iterF

lemma step_encode (l r : BinTree) :
    A079946 (tbA082358 (BinTree.node l r).encode) = (F (.node l r)).encode := by
  simp only [tbA082358, tbA082356_encode]
  obtain ⟨a, b, hab⟩ := a082356_isNode l r
  rw [hab, tbA057163_encode]
  have hmir : (BinTree.node a b).mirror = psi (.node l r) := by
    rw [← hab, mirror_a082356]
  rw [hmir]
  obtain ⟨c, d, hcd⟩ := psi_isNode l r
  rw [hcd, A079946_encode, F, hcd]

lemma iterF_isNode (n : ℕ) (l r : BinTree) : ∃ a b, iterF n (.node l r) = .node a b := by
  induction n generalizing l r with
  | zero => exact ⟨l, r, rfl⟩
  | succ n ih =>
      simp only [iterF, F]
      exact ih (psi (.node l r)) .leaf

lemma iterF_succ (n : ℕ) (t : BinTree) : iterF (n + 1) t = F (iterF n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      simp only [iterF]
      exact ih (F t)

lemma iterF_add (m n : ℕ) (t : BinTree) : iterF (m + n) t = iterF n (iterF m t) := by
  induction m generalizing t with
  | zero => simp [iterF]
  | succ m ih =>
      rw [Nat.succ_add, iterF, iterF, ih]

lemma T1_encode : T1.encode = 42 := by
  decide

lemma A122242_eq_encode (n : ℕ) (hn : 1 ≤ n) : A122242 n = (iterF (n - 1) T1).encode := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
      simp [A122242, iterF, T1_encode]
  | succ m ih =>
      change A079946 (tbA082358 (A122242 (m + 1))) = (iterF (m + 1) T1).encode
      rw [ih, iterF_succ]
      obtain ⟨a, b, hab⟩ := iterF_isNode m .leaf (.node .leaf (.node .leaf .leaf))
      rw [show T1 = .node .leaf (.node .leaf (.node .leaf .leaf)) from rfl]
      rw [hab, step_encode]

-- Section 6: Four-step template invariance

lemma F_four_template (a b v : BinTree) :
    F (F (F (F (template (.node a b) v)))) = template (wNext (.node a b)) (vNext v) := by
  obtain ⟨p1, p2, hp⟩ := psi_isNode (psi (.node a b)) .leaf
  obtain ⟨q1, q2, hq⟩ := psi_isNode (psi v) .leaf
  simp only [F, template, L1, X4, wNext, vNext, psi, psiGo] at hp hq ⊢
  rw [hp, hq]
  simp only [psi, psiGo]
  obtain ⟨r1, r2, hr⟩ := psiGo_isNode (.node q1 q2) .leaf
  rw [hr]
  simp only [psi, psiGo]

lemma wNext_isNode (w : BinTree) : ∃ a b, wNext w = .node a b :=
  ⟨_, _, rfl⟩

lemma size_wNext (w : BinTree) : (wNext w).size = w.size + 2 := by
  simp only [wNext, BinTree.size, size_psi]
  omega

lemma size_vNext (v : BinTree) : (vNext v).size = v.size + 2 := by
  simp only [vNext, BinTree.size, size_psi]
  omega

lemma iterF_four_mul_template (m : ℕ) :
    ∀ a b v : BinTree, ∃ a' b' v' : BinTree,
      iterF (4 * m) (template (.node a b) v) = template (.node a' b') v' ∧
      (BinTree.node a' b').size = (BinTree.node a b).size + 2 * m ∧
      v'.size = v.size + 2 * m := by
  induction m with
  | zero =>
      intro a b v
      exact ⟨a, b, v, rfl, by omega, by omega⟩
  | succ m ih =>
      intro a b v
      rw [show 4 * (m + 1) = 4 + 4 * m by omega, iterF_add]
      have h4 : iterF 4 (template (.node a b) v) = template (wNext (.node a b)) (vNext v) :=
        F_four_template a b v
      rw [h4]
      obtain ⟨a1, b1, hw1⟩ := wNext_isNode (.node a b)
      rw [hw1]
      obtain ⟨a', b', v', hrec, hwsz, hvsz⟩ := ih a1 b1 (vNext v)
      refine ⟨a', b', v', hrec, ?_, ?_⟩
      · have h1 := size_wNext (.node a b)
        rw [hw1] at h1
        omega
      · have h2 := size_vNext v
        omega

-- Section 7: Bit extraction lemma for trees ending in L1 on the left half

lemma encode_mod_four_L1_right (x y : BinTree) :
    (BinTree.node .leaf (.node x (.node y L1))).encode % 4 = 2 := by
  simp only [BinTree.encode, L1, BinTree.size, Nat.add_zero, Nat.mul_zero, Nat.zero_add,
    Nat.zero_mul]
  have h1 : 4 ∣ 2 ^ (1 + 2 * (1 + x.size + (1 + y.size + 1))) := by
    simpa using Nat.pow_dvd_pow 2 (show 2 ≤ 1 + 2 * (1 + x.size + (1 + y.size + 1)) by omega)
  have h2 : 4 ∣ 2 ^ (2 * x.size + 1 + 2 * (1 + y.size + 1)) := by
    simpa using Nat.pow_dvd_pow 2 (show 2 ≤ 2 * x.size + 1 + 2 * (1 + y.size + 1) by omega)
  have h3 : 4 ∣ x.encode * 2 ^ (1 + 2 * (1 + y.size + 1)) := by
    apply dvd_mul_of_dvd_right
    simpa using Nat.pow_dvd_pow 2 (show 2 ≤ 1 + 2 * (1 + y.size + 1) by omega)
  have h4 : 4 ∣ 2 ^ (2 * y.size + 1 + 2 * 1) := by
    simpa using Nat.pow_dvd_pow 2 (show 2 ≤ 2 * y.size + 1 + 2 * 1 by omega)
  have h5 : 4 ∣ y.encode * 2 ^ (1 + 2 * 1) := by
    apply dvd_mul_of_dvd_right
    norm_num
  omega

lemma bit_eq_one_of_shape (k : ℕ) (hk : 1 ≤ k) (ll lr : BinTree)
    (hll_sz : 1 ≤ ll.size) (hll_mod : ll.encode % 4 = 2) (hlr_sz : lr.size = 2 * k - 1) :
    ((BinTree.node (.node ll lr) .leaf).encode / 2 ^ (4 * k + 1)) % 2 = 1 := by
  have hlr_enc : lr.encode < 2 ^ (2 * lr.size) := encode_lt lr
  have hlr_bound : 2 * lr.encode < 2 ^ (4 * k + 1) := by
    have h1 : 2 * lr.encode < 2 ^ (2 * lr.size + 1) := by
      rw [pow_succ]; omega
    have h2 : 2 ^ (2 * lr.size + 1) ≤ 2 ^ (4 * k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set q := ll.encode / 4
  have hll_eq : ll.encode = 4 * q + 2 := by omega
  have henc : (BinTree.node (.node ll lr) .leaf).encode =
      2 ^ (4 * k + 1) * (2 ^ (2 * ll.size) + 2 ^ (2 * ll.size - 1) + 2 * q + 1) + 2 * lr.encode := by
    simp only [BinTree.encode, BinTree.size, Nat.mul_zero, Nat.add_zero]
    have e1 : 2 * (1 + ll.size + lr.size) + 1 = (4 * k + 1) + 2 * ll.size := by omega
    have e3 : 2 ^ (2 * ll.size + 1 + 2 * lr.size) * 2 ^ 1 =
        2 ^ (4 * k + 1) * 2 ^ (2 * ll.size - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have e4 : 2 ^ (1 + 2 * lr.size) * 2 ^ 1 = 2 ^ (4 * k) := by
      rw [← pow_add]
      congr 1; omega
    rw [e1, pow_add, add_mul, add_mul, e3, mul_assoc, e4, hll_eq]
    have e5 : 2 ^ (4 * k + 1) = 2 * 2 ^ (4 * k) := by rw [pow_succ]; ring
    rw [e5]
    ring
  rw [henc, Nat.mul_add_div (by positivity : 0 < 2 ^ (4 * k + 1)),
    Nat.div_eq_of_lt hlr_bound, add_zero]
  have hev1 : 2 ∣ 2 ^ (2 * ll.size) := dvd_pow_self 2 (by omega)
  have hev2 : 2 ∣ 2 ^ (2 * ll.size - 1) := dvd_pow_self 2 (by omega)
  omega

-- Section 8: Finite base check at n = 668 (k = 167) and n = 672 (k = 168)

def isBase668 (t : BinTree) : Bool :=
  match t with
  | .node (.node (.node .leaf (.node l1 (.node (.node _ _) l2))) lr) .leaf =>
      decide (l1 = L1 ∧ l2 = L1 ∧ lr.size = 333)
  | _ => false

def isTemplate672 (t : BinTree) : Bool :=
  match t with
  | .node (.node (.node .leaf (.node l1 (.node (.node (.node _ _) l2) l3)))
                 (.node .leaf (.node (.node x4 v) .leaf))) .leaf =>
      decide (l1 = L1 ∧ l2 = L1 ∧ l3 = L1 ∧ x4 = X4 ∧ v.size = 328)
  | _ => false

def checkBase : Bool :=
  let t668 := iterF 667 T1
  isBase668 t668 && isTemplate672 (iterF 4 t668)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma checkBase_true : checkBase = true := by
  decide

lemma base668_spec :
    ∃ x y lr : BinTree,
      iterF 667 T1 = .node (.node (.node .leaf (.node x (.node y L1))) lr) .leaf ∧
      lr.size = 333 := by
  have h := checkBase_true
  simp only [checkBase, Bool.and_eq_true] at h
  have h1 := h.1
  revert h1
  cases h668 : iterF 667 T1 with
  | leaf => simp [isBase668]
  | node inner rt =>
      cases rt with
      | node _ _ => simp [isBase668]
      | leaf =>
          cases inner with
          | leaf => simp [isBase668]
          | node ll lr =>
              cases ll with
              | leaf => simp [isBase668]
              | node lll llr =>
                  cases lll with
                  | node _ _ => simp [isBase668]
                  | leaf =>
                      cases llr with
                      | leaf => simp [isBase668]
                      | node l1 llrr =>
                          cases llrr with
                          | leaf => simp [isBase668]
                          | node llrrl l2 =>
                              cases llrrl with
                              | leaf => simp [isBase668]
                              | node wa wb =>
                                  simp only [isBase668, decide_eq_true_eq]
                                  rintro ⟨rfl, rfl, hsz⟩
                                  exact ⟨L1, .node wa wb, lr, rfl, hsz⟩

lemma base672_spec :
    ∃ a b v : BinTree,
      iterF 671 T1 = template (.node a b) v ∧ v.size = 328 := by
  have h := checkBase_true
  simp only [checkBase, Bool.and_eq_true] at h
  have h2 := h.2
  have hstep : iterF 4 (iterF 667 T1) = iterF 671 T1 := by
    rw [← iterF_add]
  rw [hstep] at h2
  revert h2
  cases h672 : iterF 671 T1 with
  | leaf => simp [isTemplate672]
  | node inner rt =>
      cases rt with
      | node _ _ => simp [isTemplate672]
      | leaf =>
          cases inner with
          | leaf => simp [isTemplate672]
          | node ll lr =>
              cases ll with
              | leaf => simp [isTemplate672]
              | node lll llr =>
                  cases lll with
                  | node _ _ => simp [isTemplate672]
                  | leaf =>
                      cases llr with
                      | leaf => simp [isTemplate672]
                      | node l1 llrr =>
                          cases llrr with
                          | leaf => simp [isTemplate672]
                          | node llrrl l3 =>
                              cases llrrl with
                              | leaf => simp [isTemplate672]
                              | node w l2 =>
                                  cases w with
                                  | leaf => simp [isTemplate672]
                                  | node a b =>
                                      cases lr with
                                      | leaf => simp [isTemplate672]
                                      | node lrl lrr =>
                                          cases lrl with
                                          | node _ _ => simp [isTemplate672]
                                          | leaf =>
                                              cases lrr with
                                              | leaf => simp [isTemplate672]
                                              | node lrrl lrrr =>
                                                  cases lrrr with
                                                  | node _ _ => simp [isTemplate672]
                                                  | leaf =>
                                                      cases lrrl with
                                                      | leaf => simp [isTemplate672]
                                                      | node x4 v =>
                                                          simp only [isTemplate672, decide_eq_true_eq]
                                                          rintro ⟨rfl, rfl, rfl, rfl, hsz⟩
                                                          exact ⟨a, b, v, rfl, hsz⟩

end OMAProofA179772

theorem OMA.solution : type_of% @OMA.S_oeis_a179772.main := by
  intro n hn
  open OMA.S_oeis_a179772 OMAProofA179772 in
  simp only [A179771, A179770]
  rw [A122242_eq_encode (4 * n) (by omega)]
  by_cases h167 : n = 167
  · subst h167
    obtain ⟨x, y, lr, htree, hsz⟩ := base668_spec
    rw [show 4 * 167 - 1 = 667 by omega, htree]
    exact bit_eq_one_of_shape 167 (by omega) _ lr
      (by simp [BinTree.size]) (encode_mod_four_L1_right x y) (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, n = 168 + m := ⟨n - 168, by omega⟩
    subst hm
    obtain ⟨a, b, v, h672, hvsz⟩ := base672_spec
    have hidx : 4 * (168 + m) - 1 = 671 + 4 * m := by omega
    rw [hidx, iterF_add, h672]
    obtain ⟨a', b', v', hrec, _, hvsz'⟩ := iterF_four_mul_template m a b v
    rw [hrec, template]
    have hlr_sz : (BinTree.node .leaf (.node (.node X4 v') .leaf)).size = 2 * (168 + m) - 1 := by
      simp only [BinTree.size, X4, L1]
      omega
    exact bit_eq_one_of_shape (168 + m) (by omega) _ _
      (by simp [BinTree.size]) (encode_mod_four_L1_right L1 (.node (.node a' b') L1)) hlr_sz
