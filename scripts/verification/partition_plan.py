"""Deterministic partition of the actual verified project import graph."""
from __future__ import annotations
from functools import cache

def split_graph(targets, graph, weights, aggregate):
    targets, aggregate=set(targets),set(aggregate)
    if not aggregate <= targets or not targets <= graph.keys():
        raise ValueError("Missing original project target")
    if any(aggregate & ds for k,ds in graph.items() if k not in aggregate):
        raise ValueError("An ordinary target imports an aggregate; use ordinary Lake")
    visiting=set()
    @cache
    def closure(k):
        if k in visiting:
            raise ValueError("Import cycle in project graph")
        if k not in graph:
            raise ValueError("Missing project dependency")
        visiting.add(k);out={k}
        for d in graph[k]:out.update(closure(d))
        visiting.remove(k)
        return frozenset(out)
    ordinary=targets-aggregate
    full=set().union(*(closure(k) for k in ordinary))
    terminals=ordinary-set().union(*(graph[k] for k in full))
    if full!=set().union(*(closure(k) for k in terminals)):
        raise ValueError("Terminal closures do not cover original target graph")
    cost=lambda ns:sum(weights[k] for k in ns)
    bins=[set(),set()]
    for k in sorted(terminals,key=lambda x:(-cost(closure(x)),x)):
        x=closure(k);scores=[]
        for i in range(2):
            a=bins[i]|x;b=bins[1-i];shared=a&b
            # The shared producer finishes before either child starts.
            # common + max(exclusive lanes) = max(complete lane closures).
            scores.append((max(cost(a),cost(b)),cost(a-shared),i))
        bins[min(scores)[2]].update(x)
    common=bins[0]&bins[1];left,right=(b-common for b in bins)
    if not left or not right or not common:
        raise ValueError("No useful independent partition")
    result={'common':sorted(common),'left':sorted(left),'right':sorted(right),
            'aggregate':sorted(aggregate)}
    verify_partition(targets,graph,result)
    return result

def verify_partition(targets,graph,groups):
    if set(groups)!={'common','left','right','aggregate'}:
        raise ValueError("Unexpected partition groups")
    common,left,right,aggregate=(set(groups[k]) for k in ('common','left','right','aggregate'))
    all_nodes=common|left|right|aggregate
    if sum(len(groups[k]) for k in groups)!=len(all_nodes) or all_nodes!=set(graph):
        raise ValueError("Duplicate, missing or unknown partition owner")
    if not set(targets)<=all_nodes:
        raise ValueError("Original target omitted")
    for k in common:
        if not graph[k]<=common:raise ValueError("Common imports partition")
    for lane in (left,right):
        for k in lane:
            if not graph[k]<=common|lane:raise ValueError("Sibling dependency")
    for k in aggregate:
        if not graph[k]<=all_nodes:raise ValueError("Aggregate dependency")
