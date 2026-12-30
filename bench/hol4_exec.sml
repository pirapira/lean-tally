(* The interpreter below is copied from HOL4 (src/thm/Compute.sml, (c) Oskar Abrahamsson, Magnus O. Myreen).
   It is covered by bench/LICENSE-HOL4, not by the LICENSE file at the top of this repository. *)
(* exec copied from HOL4 src/thm/Compute.sml; Arbnum replaced by Poly's IntInf (HOL4 on Poly/ML does the same) *)
type num = IntInf.int;
datatype cval = Num of num | Pair of cval * cval;
datatype cexp = Const of num | Var of int | Monop of (cval -> cval) * cexp
  | Binop of (cval -> cval -> cval) * cexp * cexp | App of int * cexp list
  | If of cexp * cexp * cexp | Let of cexp * cexp;
val cv_zero = Num 0; val cv_one = Num 1;
fun env_lookup n xs = case xs of [] => raise Fail "env" | x::xs => if n < 1 then x else env_lookup (n - 1) xs;
fun get_code f funs = Vector.sub (funs, f);
fun exec funs env ce =
  case ce of
    Const n => Num n
  | Var n => env_lookup n env
  | Monop (m, x) => m (exec funs env x)
  | Binop (b, x, y) => b (exec funs env x) (exec funs env y)
  | App (f, xs) => exec funs (exec_list funs env xs []) (get_code f funs)
  | Let (x, y) => exec funs (exec funs env x::env) y
  | If (x, y, z) => exec funs env (case exec funs env x of Num n => if n = 0 then z else y | _ => z)
and exec_list funs env xs acc = case xs of [] => List.rev acc | x::xs => exec_list funs env xs (exec funs env x::acc);
fun to_num cv = case cv of Pair _ => 0 | Num n => n;
fun do_fst x = case x of Pair (y, z) => y | _ => cv_zero;
fun do_snd x = case x of Pair (y, z) => z | _ => cv_zero;
fun do_ispair x = case x of Pair _ => cv_one | _ => cv_zero;
fun do_mkpair x y = Pair (x, y);
fun do_add x y = Num (to_num x + to_num y);
fun do_sub x y = Num (let val d = to_num x - to_num y in if d < 0 then 0 else d end);
fun do_mul x y = Num (to_num x * to_num y);
fun do_div x y = Num (IntInf.div (to_num x, to_num y)) handle Div => cv_zero;
fun do_mod x y = Num (IntInf.mod (to_num x, to_num y)) handle Div => Num (to_num x);
fun do_eq x y = if x = y then cv_one else cv_zero;
fun do_less x y = case x of Pair _ => cv_zero | Num n => case y of Pair _ => cv_zero | Num m => if n < m then cv_one else cv_zero;
val add = fn (a,b) => Binop(do_add,a,b) and sub = fn (a,b) => Binop(do_sub,a,b) and mul = fn (a,b) => Binop(do_mul,a,b)
and dv = fn (a,b) => Binop(do_div,a,b) and md = fn (a,b) => Binop(do_mod,a,b) and eq = fn (a,b) => Binop(do_eq,a,b)
and lt = fn (a,b) => Binop(do_less,a,b) and pr = fn (a,b) => Binop(do_mkpair,a,b)
and fst' = fn a => Monop(do_fst,a) and snd' = fn a => Monop(do_snd,a) and isp = fn a => Monop(do_ispair,a);
val V = Var; val C = Const;
val code = Vector.fromList [
 (* 0 sum b a *)        If (V 0, App(0,[sub(V 0,C 1), add(V 1,V 0)]), V 1),
 (* 1 fib n *)          If (lt(V 0,C 2), V 0, add(App(1,[sub(V 0,C 1)]), App(1,[sub(V 0,C 2)]))),
 (* 2 collatz n acc *)  If (eq(V 0,C 1), V 1, If (md(V 0,C 2), App(2,[add(mul(C 3,V 0),C 1), add(V 1,C 1)]), App(2,[dv(V 0,C 2), add(V 1,C 1)]))),
 (* 3 colsum n acc *)   If (V 0, App(3,[sub(V 0,C 1), add(V 1, App(2,[V 0, C 0]))]), V 1),
 (* 4 gen n x acc *)    If (V 0, App(4,[sub(V 0,C 1), md(add(mul(V 1,C 1103515245),C 12345),C 2147483648), pr(V 1,V 2)]), V 2),
 (* 5 split l a b *)    If (isp(V 0), App(5,[snd'(V 0), pr(fst'(V 0),V 2), V 1]), pr(V 1,V 2)),
 (* 6 merge a b acc *)  If (isp(V 0), If (isp(V 1), If (lt(fst'(V 1),fst'(V 0)), App(6,[V 0,snd'(V 1),pr(fst'(V 1),V 2)]), App(6,[snd'(V 0),V 1,pr(fst'(V 0),V 2)])), App(7,[V 0,V 2])), App(7,[V 1,V 2])),
 (* 7 revonto a acc *)  If (isp(V 0), App(7,[snd'(V 0), pr(fst'(V 0),V 1)]), V 1),
 (* 8 msort l *)        If (isp(V 0), If (isp(snd'(V 0)), Let(App(5,[V 0,C 0,C 0]), App(6,[App(8,[fst'(V 0)]), App(8,[snd'(V 0)]), C 0])), V 0), V 0),
 (* 9 hash l h *)       If (isp(V 0), App(9,[snd'(V 0), md(add(mul(V 1,C 31),fst'(V 0)),C 1000000007)]), V 1)
];
(* merge produces acc reversed: use a final reverse (merge ends by pushing the rest onto acc, so result is descending); fix by reversing *)
fun time nm e = let val t = Timer.startRealTimer() val r = exec code [] e val ms = Time.toMicroseconds (Timer.checkRealTimer t) in
  print (nm ^ ": " ^ (case r of Num n => IntInf.toString n | _ => "pair") ^ "  " ^ LargeInt.toString ms ^ " us\n") end;
val _ = time "sum 1e6" (App(0,[C 1000000, C 0]));
val _ = time "collatz 3000" (App(3,[C 3000, C 0]));
val _ = time "sum 1e6" (App(0,[C 1000000, C 0]));
val _ = time "collatz 3000" (App(3,[C 3000, C 0]));
val _ = time "sum 1e6" (App(0,[C 1000000, C 0]));
val _ = time "collatz 3000" (App(3,[C 3000, C 0]));
val _ = time "sum 1e6" (App(0,[C 1000000, C 0]));
val _ = time "collatz 3000" (App(3,[C 3000, C 0]));
val _ = time "sum 1e6" (App(0,[C 1000000, C 0]));
val _ = time "collatz 3000" (App(3,[C 3000, C 0]));
