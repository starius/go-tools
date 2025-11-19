package pkg

import "errors"

func acquire(flag bool) (func(), error) {
	if flag {
		return nil, errors.New("stop")
	}

	return func() {}, nil
}

func acquireOther(flag bool) (func(), error) {
	if flag {
		return func() {}, errors.New("fail")
	}

	return nil, nil
}

func bad(flag bool) {
	release, err := acquire(flag)
	defer release() //@ diag(`cleanup function returned by acquire may be nil when err is non-nil; check the error before deferring`)
	if err != nil {
		return
	}
}

func ok(flag bool) {
	release, err := acquire(flag)
	if err != nil {
		return
	}
	defer release()
}

func okOther(flag bool) {
	release, err := acquireOther(flag)
	defer release()
	if err != nil {
		return
	}
}
