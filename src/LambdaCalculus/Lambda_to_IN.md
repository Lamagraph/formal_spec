* Agent of type a.
* a0 and a1 --- two instances of type a.
* Suppose all a, b, c and d has arity 2 (promary + 2 secondary ports). Id of primary port is 0. Reduction rules examples:
   * a |><| b -> wire (a.1.target, b.2.target), wire(a.2.target, b.1.target). 'traget' to identify respective interface connection. 
   * c |><| d -> a0(0 <- c.1.target, 1 <- a1.0, 2 <- d.1.target), a1(0 <- a0.2, 1 <- c.2.tarfet, 2 <- d.2.target). Reductoin produces two agents of type a with respective connection between ports.

Lambda calculus to interactio nets. Extracted form here: https://zicklag.katharos.group/blog/interaction-nets-combinators-calculus/
1. Three types of agents
    1. a of arity 2 (constructor)
    2. d of arity 2 (dumplicator)
    3. e of arity 0 (earaser)
2. Interaction rules
    1. a |><| d -> d0(0 <- a.1.target, 1 <- a0.1 , 2 <- a1.1), d1(0 <- a.2.target, 1 <- a0.2, 2 <- a1.2), a0(0 <- d.1.target, 1 <- d0.1, 2 <- d1.1), a1(0 <- d.2.target, 1 <- d0.2, 2 <- d1.2)
    2. a0 |><| a1 -> wire(a0.1.target, a1.1.target), wire(a0.2.target, a1.2.target)
    3. d0 |><| d1 -> wire(d0.1.target, d1.1.target), wire(d0.2.target, d1.2.target)
    4. e0 |><| e1 -> empty net
    5. e |><| d -> e0(0 -> d.1.target), e1(0 -> d.2.target)
    6. e |><| a -> e0(0 -> a.1.target), e1(0 -> a.2.target)
3. We a working with closed lambda terms. No free wariables.
4. Translation rules (inductive by lambda term structure)
    1. d (duplicator) used to duplicate variables in body
    2. e (earaser)  used to remove obsolete subnet (garbage collector)
    3. lambda abstraction term l translate to a: a(0 <- out/free, 1 <- l.body, 2 <- l.arg)
    4. application term l translate to  a: a(0 <- l.func, 1 <- res/free, 2 <- l.arg)
5. Examples
    1. \x.x translates to: a(0 <- free, 1 <- a.2, 2 <- a.1) So it is a single node where primary ports connected to each other.
    2. \x.xx translates to: a0(0 <- free, 1 <- a1.1, 2 <- d.0), d(0 <- a0.2, 1 <- a1.2, 2 <- a1.0), a1(0 <- d.2, 1 <- a0.1, 2 <- d.1) . Inside this lambda we have application of x to x. This applcation translated by 4.4. and duplicator used to duplicate x.
    3. Having \x.x and \x.xx transated we can easely translate (\x.xx)(\x.x) by adding yet anoter application with 4.4. Result for (\x.xx)(\x.x): a0(0 <- a3.0, 1 <- a1.1, 2 <- d.0), d(0 <- a0.2, 1 <- a1.2, 2 <- a1.0), a1(0 <- d.2, 1 <- a0.1, 2 <- d.1), a2(0 <- a3.2, 1 <- a2.2, 2 <- a2.1), a3(0 <- a0.0, 1 <- free , 2 <- a2.0)
    4. Step-by-step reduction for (\x.xx)(\x.x)
        1. Active pair is a3 |><| a0. Resulting net. d(0 <- a2.0, 1 <- a1.2, 2 <- a1.0), a1(0 <- d.2, 1 <- a0.1, 2 <- d.1), a2(0 <- a3.2, 1 <- free, 2 <- a2.1)
        2. Active pair is d |><| a2. Resulting net. 
          d0(0 <- d1.0, 1 <- a0.1, 2 <- a1.1),
          d1(0 <- d0.0, 1 <- a0.2, 2 <- a1.2),
          a0(0 <- a2.2, 1 <- d0.1, 2 <- d1.1),
          a1(0 <- a2.0, 1 <- d0.2, 2 <- d1.2),
          a2(0 <- a1.0, 1 <- free, 2 <- a0.0)
        3. Two acive pairs: d0 |><| d1 and a1 |><| a2. Let redue d0 |><| d1 first.
           Result: 
              a0(0 <- a2.2, 1 <- a0.2, 2 <- a0.1),
              a1(0 <- a2.0, 1 <- a1.2, 2 <- a1.1),
              a2(0 <- a1.0, 1 <- free, 2 <- a0.0)
            Then a1 |><| a2
            Result: 
              a0(0 <- free, 1 <- a0.2, 2 <- a0.1),
              
