"""Read compiled source-window evidence without fabricating precise instants.

This is the shared projection/CLI reader for Lean's exported RecordedWindow.
It does not decide legal consequences or normalize an unspecified legal clock.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Observation:
    day: int
    tick: int | None = None
    basis: str | None = None


def _boundary(value):
    if type(value) is int:
        return value, None
    if (isinstance(value, dict) and type(value.get("day")) is int
            and type(value.get("tick")) is int and value["tick"] >= 0
            and value.get("precision") in {"hour", "minute", "second", "fractionalSecond"}):
        return value["day"], value["tick"]
    raise ValueError("invalid recorded legal boundary")


def _order(boundary):
    day, tick = boundary
    # A date is the legal-day boundary, not an invented time of day.
    return day, tick is not None, tick if tick is not None else 0


def _window(window):
    if not isinstance(window, dict):
        return None
    try:
        start = _boundary(window["from"])
        stop = None if window["until"] is None else _boundary(window["until"])
        basis = window.get("timeBasis", "legal day")
        if not isinstance(basis, str) or not basis.strip():
            return None
        if "timeBasis" not in window and (start[1] is not None or (stop and stop[1] is not None)):
            return None
        if stop is not None and not _order(start) < _order(stop):
            return None
        return start, stop, basis
    except (KeyError, ValueError, TypeError):
        return None


def active_at(window, observation: int | Observation) -> bool | None:
    """True only when independently recorded evidence determines applicability."""
    parsed = _window(window)
    if parsed is None:
        return None
    if type(observation) is int:
        observation = Observation(observation)
    start, stop, basis = parsed
    if observation.tick is not None:
        if observation.basis != basis or type(observation.tick) is not int or observation.tick < 0:
            return None
    elif ((start[0] == observation.day and start[1] is not None)
          or (stop is not None and stop[0] == observation.day and stop[1] is not None)):
        return None  # A date observation cannot assert one side of a subday transition.
    point = _order((observation.day, observation.tick))
    return _order(start) <= point and (stop is None or point < _order(stop))


def active_at_start(context, window) -> bool | None:
    """The exact recorded start is evidence only on the same legal basis."""
    parsed, required = _window(window), _window(context)
    if parsed is None or required is None:
        return None
    start, _, basis = parsed
    if basis != required[2]:
        return None
    # A recorded date boundary is the ordered beginning of that legal day.
    required_start, required_stop, _ = required
    return _order(required_start) <= _order(start) and (required_stop is None or _order(start) < _order(required_stop))
